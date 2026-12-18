import Renyi.OAlign

/-! # A union estimate for Hellinger affinity -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω I : Type} [Fintype Ω] {P : Law Ω} {s : Finset ℤ} {U : Finset I}

def batch (P : Law Ω) (X : Ω → ℤ) (F : Ω → ℝ) (v : ℤ) :=
  P.E fun x => F x * flag (X x = v)

lemma batch_nn (P : Law Ω) (X : Ω → ℤ) {F : Ω → ℝ} (hf : ∀ x, 0 ≤ F x) (v : ℤ) :
    0 ≤ batch P X F v := P.nonneg fun x => mul_nonneg (hf x) (flag_nonneg _)

lemma batch_sum (P : Law Ω) (X : Ω → ℤ) {F : Ω → ℝ} (hf : ∀ x, 0 ≤ F x) (s : Finset ℤ) :
    ∑ v ∈ s, batch P X F v ≤ P.E F := by
  unfold batch
  rw [← P.sumE]
  apply P.mono
  intro x
  rw [← mul_sum]
  apply mul_le_of_le_one_right (hf _)
  by_cases h : X x ∈ s
  · rw [sum_eq_single_of_mem _ h,flag_true rfl]
    exact fun _ _ he => flag_false (Ne.symm he)
  rw [sum_eq_zero fun v hv => flag_false (show X x ≠ v from by aesop)]
  exact zero_le_one

lemma batch_affinity (X : Ω → ℤ) {d : ℤ → ℝ} {F : Ω → ℝ} {G : I → Ω → ℝ}
    (hf : ∀ x, 0 ≤ F x) (hg : ∀ i x, 0 ≤ G i x)
    (hh : ∀ x, 1 ≤ F x + ∑ i ∈ U, G i x) :
    affinity s d (hist P X) ≤ affinity s d (batch P X F) +
      ∑ i ∈ U, affinity s d (batch P X (G i)) := by
  have hu (v) : hist P X v ≤ batch P X F v + ∑ i ∈ U, batch P X (G i) v := by
    unfold hist Law.pr batch
    rw [← P.sumE,← P.add]
    apply P.mono
    intro x
    rw [← sum_mul,← add_mul]
    exact le_mul_of_one_le_left (flag_nonneg _) (hh _)
  have hq (v) : √(hist P X v) ≤ √(batch P X F v) + ∑ i ∈ U, √(batch P X (G i) v) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, (hu v).trans ?_⟩
    rw [add_sq,sq_sqrt (batch_nn _ _ hf v)]
    have ht := sum_sq_le_sq_sum_of_nonneg (s := U)
      (f := fun i => √(batch P X (G i) v)) (fun _ _ => sqrt_nonneg _)
    simp only [sq_sqrt (batch_nn _ _ (hg _) _)] at ht
    exact add_le_add (le_add_of_nonneg_right (by positivity)) ht
  unfold affinity
  rw [sum_comm (s := U),← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (hq v) (sqrt_nonneg _)

lemma bound_batch {X : Ω → ℤ} {d : ℤ → ℝ} {F : Ω → ℝ} {w : ℤ → ℝ} {C : ℝ}
    (hh : ∀ v, batch P X F v ≤ C^2 * w v) (hc : 0 ≤ C) :
    affinity s d (batch P X F) ≤ C * affinity s d w := by
  unfold affinity
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm C,← sqrt_sq hc,← sqrt_mul (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hh v)) (sqrt_nonneg _)

end
end Astra.Orders
