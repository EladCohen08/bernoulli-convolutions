import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiCollision

/-! # A collision example with a second expanding real conjugate -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Polynomial

def b : ℝ := √φ

lemma b_sq : b^2 = φ := sq_sqrt goldenRatio_pos.le
lemma b_gt : 1 < b := (lt_sqrt zero_le_one).mpr (by simpa using one_lt_goldenRatio)
lemma b_lt : b < 2 := (sqrt_lt goldenRatio_pos.le (by norm_num)).mpr
  (goldenRatio_lt_two.trans (by norm_num))
lemma b_pos : 0 < b := zero_lt_one.trans b_gt

lemma b_alg : IsAlgebraic ℚ b := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [b_sq]
  have h : IsAlgebraic ℚ (√5 : ℝ) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 5
  have h2 : IsAlgebraic ℚ (2:ℝ) := by
    exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 2
  rw [goldenRatio,div_eq_mul_inv]
  exact (isAlgebraic_one.add h).mul h2.inv

/-- A polynomial in the golden ratio has the same two integral coordinates
under the two real embeddings. -/
lemma pair_coordinates (P : ℤ[X]) :
    ∃ a c : ℤ, aeval φ P = (a:ℝ)+c*φ ∧ aeval ψ P = (a:ℝ)+c*ψ := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a,0,by simp,by simp⟩
  | add _ _ h k =>
    obtain ⟨a,c,h1,h2⟩ := h
    obtain ⟨d,e,h3,h4⟩ := k
    exact ⟨a+d,c+e,by rw [map_add,h1,h3];push_cast;ring,
      by rw [map_add,h2,h4];push_cast;ring⟩
  | monomial n a ih =>
    obtain ⟨d,e,h1,h2⟩ := ih
    refine ⟨e,d+e,?_,?_⟩
    · rw [pow_succ,← mul_assoc,map_mul,h1,aeval_X]
      push_cast
      linear_combination (e:ℝ)*goldenRatio_sq
    rw [pow_succ,← mul_assoc,map_mul,h2,aeval_X]
    push_cast
    linear_combination (e:ℝ)*goldenConj_sq

lemma zero_transfer {u v : ℝ} (hu : Irrational u) {a c : ℤ}
    (he : (a:ℝ)+c*u = 0) : (a:ℝ)+c*v = 0 := by
  by_cases hz : c = 0
  · simpa [hz] using he
  apply False.elim
  apply hu.ne_rat (-(a:ℚ)/c)
  push_cast
  exact (eq_div_iff (by exact_mod_cast hz : (c:ℝ) ≠ 0)).mpr (by linarith only [he])

lemma conjugate_zero (P : ℤ[X]) : aeval φ P = 0 ↔ aeval ψ P = 0 := by
  obtain ⟨a,c,h1,h2⟩ := pair_coordinates P
  rw [h1,h2]
  exact ⟨zero_transfer goldenRatio_irrational,zero_transfer goldenConj_irrational⟩

end
end Astra.Fibres.TestCase
