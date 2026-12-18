import Renyi.RVBinary
import Renyi.CBinary

/-! # An explicit rational window where the half-order entropy exceeds the ambient scale -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density RandomSeries
variable {p r q l : ℝ}


/-- No numerical approximations are used in either pressure evaluation. -/
lemma exact_order {l : ℝ} (hd : NoOverlap l) (hq : q ≠ 1) (hq' : 0 ≤ q) {u : ℝ}
    (he : (64:ℝ)^q = u) :
    profile (bitMeasure (1/65)) dig l (ENNReal.ofReal q) =
      -(log (1+u) - q*log 65)/(q-1) := by
  rw [binary_rate hd (by norm_num) (by norm_num) hq' hq,
    show (1:ℝ)-1/65 = 64/65 by norm_num,Real.div_rpow (by norm_num) (by norm_num),
    Real.div_rpow (by norm_num) (by norm_num),one_rpow,← add_div,
    log_div (by positivity) (by positivity),log_rpow (by norm_num),he]

lemma exact_half (hd : NoOverlap l) :
    profile (bitMeasure (1/65)) dig l (ENNReal.ofReal (1/2)) = log (81/65) := by
  have he : (64:ℝ)^(1/2:ℝ) = 8 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [exact_order hd (by norm_num) (by norm_num) he,
    log_div (by norm_num) (by norm_num),show (81:ℝ) = (1+8)^2 by norm_num,log_pow]
  push_cast
  ring

lemma exact_two_thirds (hd : NoOverlap l) :
    profile (bitMeasure (1/65)) dig l (ENNReal.ofReal (2/3)) = log (4913/4225) := by
  have he : (64:ℝ)^(2/3:ℝ) = 16 := by
    rw [← pow_left_inj₀ (by positivity) (by norm_num : (0:ℝ) ≤ 16)
      (by decide : (3:ℕ) ≠ 0),← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [exact_order hd (by norm_num) (by norm_num) he,
    log_div (by norm_num) (by norm_num),show (4913:ℝ) = (1+16)^3 by norm_num,
    show (4225:ℝ) = 65^2 by norm_num,log_pow,log_pow]
  push_cast
  ring

lemma half_cross (hd : NoOverlap l) (hl : 65/81 < l) (hu : l < 4225/4913) :
    log l⁻¹ < profile (bitMeasure (1/65)) dig l (ENNReal.ofReal (1/2)) ∧
      profile (bitMeasure (1/65)) dig l (ENNReal.ofReal (2/3)) < log l⁻¹ := by
  have hl0 : 0 < l := by linarith
  rw [exact_half hd,exact_two_thirds hd]
  refine ⟨log_lt_log (by positivity) ?_,log_lt_log (by positivity) ?_⟩
  · rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith
  rw [← one_div,lt_div_iff₀ hl0]; linarith

end
end Astra.Scenery
