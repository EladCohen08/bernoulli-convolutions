import Renyi.OYoung

/-! # Passing a convolution estimate to a subprobability -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {Ω α : Type} [Fintype Ω] [Fintype α] {A : Alphabet α}
    {β q g δ a b : ℝ} {n : ℕ} {P : Law Ω} {F : Ω → ℝ}

def positive (P : Law Ω) (F : Ω → ℝ) := univ.filter (fun x => 0 < P.w x * F x)

lemma on_positive (hf : ∀ x, 0 ≤ F x) (P : Law Ω) (f : Ω → ℝ) :
    ∑ x ∈ positive P F, P.w x * F x * f x = P.E (fun x => F x * f x) := by
  unfold Law.E
  simp_rw [← mul_assoc]
  refine sum_subset (subset_univ _) fun x hx hn => ?_
  have hh : P.w x * F x = 0 := le_antisymm
    (le_of_not_gt fun he => hn (mem_filter.mpr ⟨hx,he⟩)) (mul_nonneg (P.pos x) (hf x))
  rw [hh,zero_mul]

def restrictLaw (P : Law Ω) (F : Ω → ℝ) (hf : ∀ x, 0 ≤ F x) (hp : 0 < P.E F) :
    Law (positive P F) where
  w x := P.w x * F x / P.E F
  pos x := (div_pos (mem_filter.mp x.property).2 hp).le
  total := by
    rw [← sum_div,Finset.sum_coe_sort _ (fun x => P.w x * F x)]
    have he := on_positive hf P (fun _ => 1)
    simp only [mul_one] at he
    rw [he,div_self hp.ne']

lemma restrict_E (hf : ∀ x, 0 ≤ F x) (hp : 0 < P.E F) (f : Ω → ℝ) :
    (restrictLaw P F hf hp).E (fun x => f x.val) =
      P.E (fun x => F x * f x) / P.E F := by
  simp only [Law.E,restrictLaw,div_mul_eq_mul_div,← sum_div]
  rw [Finset.sum_coe_sort _ (fun x => P.w x * F x * f x),on_positive hf]
  rfl

def shade (P : Law Ω) (F : Ω → ℝ) (V : Ω → ℤ) (u : ℤ → ℝ) (i : ℤ) :=
  P.E fun y => F y * u (i-V y)

lemma shade_nn (P : Law Ω) (V : Ω → ℤ) (hf : ∀ x, 0 ≤ F x) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (i : ℤ) : 0 ≤ shade P F V u i :=
  P.nonneg fun x => mul_nonneg (hf x) (hu _)

lemma shade_budget (P : Law Ω) (V : Ω → ℤ) (hf : ∀ x, 0 ≤ F x) {u : ℤ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hq : 1 < q) (hh : Budget q u a) :
    Budget q (shade P F V u) ((P.E F)^q * a) := by
  have hb := blend (s := univ) (K := fun x i => u (i-V x)) hq.le
    (fun x _ => mul_nonneg (P.pos x) (hf x)) (fun _ _ _ => hu _)
    (fun _ _ => hh.reindex fun _ _ he => sub_left_inj.mp he)
  simp only [mul_assoc] at hb
  exact hb

lemma subprob (h : Young A β q δ g n) (hq : 1 < q) {V : Ω → ℤ}
    (hf : ∀ x, 0 ≤ F x) (hu : P.E F ≤ 1)
    (hw : ∀ x, 0 < P.w x * F x → |(V x:ℝ)| ≤ β^n/2)
    (ha : ∀ v, batch P V F v ≤ exp (-δ*n)*exp (-b))
    (hc : a ≤ g*n) (hd : a ≤ q*b) :
    Budget q (shade P F V (hist (wordLaw A n) (bin A β n)))
      (coarse A β q n * exp (-a)) := by
  rcases le_total (P.E F) (exp (-b)) with he|he
  · apply (shade_budget P V hf (hist_nn _ _) hq (en_budget _ _ (by linarith))).weaken
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (coarse_pos A β q n).le
    refine (rpow_le_rpow (P.nonneg hf) he (by linarith : 0 ≤ q)).trans ?_
    rw [rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    linarith
  have hp := (exp_pos _).trans_le he
  let Q := restrictLaw P F hf hp
  let Z := fun x : positive P F => V x.val
  have hQ : Q.Full := fun x => div_pos (mem_filter.mp x.property).2 hp
  have ht (v) : hist Q Z v ≤ exp (-δ*n) := by
    rw [hist,Law.pr]
    change (restrictLaw P F hf hp).E (fun x => flag (V x.val = v)) ≤ _
    rw [restrict_E hf hp (fun x => flag (V x = v)),div_le_iff₀ hp]
    exact (ha v).trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  let u := hist (wordLaw A n) (bin A β n)
  have hh := h Q Z hQ (fun x => hw x.val (mem_filter.mp x.property).2) ht
  have h1 : shade P F V u = fun i => P.E F * blur Q Z u i := by
    ext i
    unfold blur Z Q
    rw [restrict_E hf hp (fun x => u (i-V x)),mul_div_cancel₀ _ hp.ne']
    rfl
  change Budget q (shade P F V u) _
  rw [h1]
  have hh' := hh.mul (D := P.E F) (fun _ => Q.nonneg fun _ => hist_nn ..) hp.le
  apply hh'.weaken
  refine (mul_le_of_le_one_left (mul_nonneg (coarse_pos ..).le (exp_pos _).le)
    (rpow_le_one hp.le hu (by linarith))).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (coarse_pos ..).le

end
end Astra.Orders
