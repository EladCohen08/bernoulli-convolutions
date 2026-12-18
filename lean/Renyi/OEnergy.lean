import Renyi.SqCoarse

/-! # Energy of a finite observation

The finite-support formulation lets us work on translated grids
without repeatedly choosing a common interval containing them.
-/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section

variable {Ω I : Type} [Fintype Ω] {q a b D : ℝ} {f g : I → ℝ}

def Budget (q : ℝ) (f : I → ℝ) (a : ℝ) := ∀ s : Finset I, ∑ i ∈ s, f i ^ q ≤ a

lemma Budget.weaken (h : Budget q f a) (hab : a ≤ b) : Budget q f b :=
  fun s => (h s).trans hab

lemma Budget.mono (h : Budget q f a) (hq : 0 ≤ q) (hg : ∀ i, 0 ≤ g i) (he : ∀ i, g i ≤ f i) :
    Budget q g a := fun s => (sum_le_sum fun i _ =>
      Real.rpow_le_rpow (hg i) (he i) hq).trans (h s)

lemma Budget.reindex (h : Budget q f a) {κ : Type} {c : κ → I} (hc : Function.Injective c) :
    Budget q (fun j => f (c j)) a := by
  intro s
  simpa only [sum_image hc.injOn] using h (s.image c)

lemma Budget.mul (h : Budget q f a) (hf : ∀ i, 0 ≤ f i) (hd : 0 ≤ D) :
    Budget q (fun i => D*f i) (D^q*a) := by
  intro s
  simp only [Real.mul_rpow hd (hf _),← mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) (Real.rpow_nonneg hd _)

lemma power_step (ha : 0 ≤ a) (hq : 1 < q) : a^q = a * a^(q-1) := by
  rw [mul_comm,← Real.rpow_add_one' ha (by linarith : q-1+1 ≠ 0),sub_add_cancel]

def hist (P : Law Ω) (c : Ω → I) (i : I) := P.pr (fun x => c x = i)
def en (P : Law Ω) (c : Ω → I) (q : ℝ) := ∑ i ∈ univ.image c, hist P c i ^ q

lemma hist_nn (P : Law Ω) (c : Ω → I) (i : I) : 0 ≤ hist P c i :=
  P.nonneg (fun _ => flag_nonneg _)

lemma hist_eq (P : Law Ω) (c : Ω → I) (x : Ω) : hist P c (c x) = P.cell c x :=
  (P.cell_eq _ _).symm

lemma hist_zero (P : Law Ω) {c : Ω → I} {i : I} (h : i ∉ univ.image c) :
    hist P c i = 0 := by
  refine (P.cong (g := fun _ => 0) (f := fun x => flag (c x = i)) ?_).trans (P.const _)
  exact fun x => flag_false (fun he => h (mem_image.mpr ⟨x,mem_univ _,he⟩))

lemma hist_sum (P : Law Ω) (c : Ω → I) (f : I → ℝ) :
    ∑ i ∈ univ.image c, hist P c i * f i = P.E (fun x => f (c x)) := by
  simp only [hist,Law.pr,Law.E,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (c x) (mem_image_of_mem _ (mem_univ _)),flag_true rfl,mul_one]
  intro i _ he
  simp [Ne.symm he]

lemma hist_one (P : Law Ω) (c : Ω → I) : ∑ i ∈ univ.image c, hist P c i = 1 := by
  simpa only [mul_one,Law.const] using hist_sum P c (fun _ => 1)

lemma en_budget (P : Law Ω) (c : Ω → I) (hq : 0 < q) :
    Budget q (hist P c) (en P c q) := by
  intro s
  apply le_trans (b := ∑ i ∈ s ∪ univ.image c, hist P c i^q)
  · exact sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun i _ _ => Real.rpow_nonneg (hist_nn _ _ _) _)
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro i _ hi
  rw [hist_zero _ hi,Real.zero_rpow hq.ne']

lemma en_pos (P : Law Ω) (c : Ω → I) (q : ℝ) : 0 < en P c q := by
  have h : ∃ i ∈ univ.image c, 0 < hist P c i := by
    by_contra! hn
    have ht := sum_nonpos hn
    rw [hist_one] at ht
    exact zero_lt_one.not_ge ht
  obtain ⟨i,hi,hp⟩ := h
  exact sum_pos' (fun j _ => Real.rpow_nonneg (hist_nn _ _ j) _) ⟨i,hi,Real.rpow_pos_of_pos hp _⟩

lemma en_one (P : Law Ω) (c : Ω → I) (hq : 1 < q) : en P c q ≤ 1 :=
  (Renyi.sum_pow_le (s := univ.image c) (fun i _ => hist_nn P c i) hq).trans_eq
    (by rw [hist_one,Real.one_rpow])

lemma en_cell (P : Law Ω) (c : Ω → I) (hq : 1 < q) :
    en P c q = P.E (fun x => P.cell c x ^ (q-1)) := by
  unfold en
  simp_rw [power_step (hist_nn P c _) hq]
  simpa only [hist_eq] using hist_sum P c (fun i => hist P c i ^ (q-1))

lemma en_refine (P : Law Ω) {κ : Type} {c : Ω → I} {d : Ω → κ} (hc : Reads c d)
    (hq : 1 < q) : en P c q ≤ en P d q := by
  rw [en_cell _ _ hq,en_cell _ _ hq]
  apply P.mono
  intro x
  have hn := hist_nn P c (c x)
  rw [hist_eq] at hn
  exact rpow_le_rpow hn (P.cell_mono hc x) (sub_nonneg.mpr hq.le)

end
end Astra.Orders
