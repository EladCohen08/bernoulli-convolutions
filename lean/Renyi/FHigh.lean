import Renyi.FFibre

/-! # Iterating the large-union estimate -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
  {Z F : Ω → ℝ} {T : Ω → Prop} {q a g : ℝ}

lemma rows_all (P : Law Ω) (Q : Law Γ) (B : ℝ) (Z : Ω → ℝ) (Y : Γ → ℝ)
    (F : Ω → ℝ) (T : Ω → Prop) (g : ℝ) :
    row P Q B Z Y (fun x => F x*exp (g*flag (T x))) =
      fun v => ∑ i ∈ univ.image (fun x => ⌊Z x⌋), weighted P Q B Z Y F T g i v := by
  funext v
  unfold weighted row
  rw [← P.sumE]
  apply P.cong
  intro x
  rw [sum_eq_single_of_mem ⌊Z x⌋ (mem_image_of_mem (fun y => ⌊Z y⌋) (mem_univ x))]
  · simp [part]
  exact fun i _ hi => by simp [part,Ne.symm hi]

def stepFactor (q : ℝ) : ℝ := 7^(q-1) * (9^q * (9^q*2^q))

lemma stepFactor_pos (q : ℝ) : 0 < stepFactor q := by unfold stepFactor; positivity

variable {α : Type} [Fintype α] {A : Alphabet α} {β δ η c : ℝ}
  {n M J N r K : ℕ} {S : Test A β δ} {W : Window S n r M J}

lemma collect_rows (h : Young A β q η c M) (hq : 1 < q) (hb : 1 < β) (hB : 64 ≤ β^M)
    (hf : ∀ x, 0 ≤ F x) (hp : Budget q (batch P (fun x => ⌊Z x⌋) F) a)
    (ha : ∀ z, P.E (fun x => F x * flag (T x)*flag (|β^M*Z x-z| ≤ 1)) ≤
      exp (-(2*η*M))*P.E (fun x => F x*flag (|β^M*Z x-z| ≤ 2*β^M)))
    (hc : g*q ≤ c*M) (hd : g ≤ η*M) :
    Budget q (row P (wordLaw A M) (β^M) Z (block A β M) (fun x => F x*exp (g*flag (T x))))
      ((stepFactor q * coarse A β q M)*a) := by
  let s := univ.image (fun x => ⌊Z x⌋)
  let u := weighted P (wordLaw A M) (β^M) Z (block A β M) F T g
  have hb' : 0 < β^M := by positivity
  have hn (i) (_ : i ∈ s) (v) : 0 ≤ u i v :=
    row_nn _ _ _ _ _ (fun x => mul_nonneg (part_nonneg hf i x) (exp_pos _).le) v
  have ho (v) : ((s.filter (fun i => u i v ≠ 0)).card:ℝ) ≤ 2*3+1 :=
    neighbors (by norm_num) (z := v/β^M)
      (fun i hi => row_loc hB (block_bound A hb M) (mem_filter.mp hi).2)
  have hu (i) (_ : i ∈ s) := row_paid h hq hb' hf ha hc hd i
  rw [rows_all]
  refine (collect hq.le hn (by norm_num) ho hu).weaken ?_
  rw [← sum_mul]
  have ht : 0 ≤ Orders.toll q (coarse A β q M) := by
    have := coarse_pos A β q M
    unfold Orders.toll; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (around_bound hb' hq hf hp s) ht) (by positivity)).trans_eq ?_
  rw [show (2*3+1:ℝ) = 7 by norm_num]
  unfold Orders.toll stepFactor
  ring

namespace Schedule
variable (V : Schedule W N) (e : Fin K) {θ : ℝ}

lemma high_bank (hk : Skip S K) (hq : 1 < q) (hB : 64 ≤ β^M)
    (h : Young A β q η c M) (he : 2*η = loss S.T.L*θ)
    (hc : g*q ≤ c*M) (hd : g ≤ η*M) :
    Budget q (bank (wordLaw A M) (β^M) (block A β M) (V.good e θ) g N)
      ((stepFactor q * coarse A β q M)^N) := by
  apply propagate hq
  intro l a ha
  rw [funext (V.high_step e θ g l)]
  have hh := V.paid_ball e θ g hk l
  simp only [← mul_assoc,← he] at hh
  exact collect_rows (P := pastLaw A M N)
    (Z := front (β^M) (block A β M) l.val) (T := V.good e θ l)
    h hq S.hb hB (fun _ => (exp_pos _).le) ha hh hc hd

end Schedule
end
end Astra.Free
