import Renyi.RVStrict
import Renyi.RVExactExample
import Renyi.RVBinaryLength
import Renyi.YPublic

/-! # A rational counterexample to the unclipped entropy prediction at low orders -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density RandomSeries
variable {p r q l : ℝ}


/-- Half-order entropy is strictly above threshold, yet all positive
orders below one have dimension strictly below one. The Lebesgue-typical
exponent is strictly larger than one on the whole interval. -/
def StrictWindow (l : ℝ) : Prop :=
  let μ := bernoulliConv l (1/65)
  log l⁻¹ < profile (bitMeasure (1/65)) dig l (ENNReal.ofReal (1/2)) ∧
  Measure.MutuallySingular μ volume ∧
  (∀ q : ℝ, 0 < q → q < 1 → ∃ s : ℝ, s < 1 ∧ HasLqDimension μ q s) ∧
  ∃ a : ℝ, 1 < a ∧ ∀ᵐ x ∂volume.restrict (Set.Ioo 0 (1/(1-l))), x ∈ level μ a

theorem strict_window (hl : 65/81 < l) (hu : l < 4225/4913)
    (ha : IsAlgebraic ℚ l) (hd : NoOverlap l) : StrictWindow l := by
  have hl0 : 0 < l := by linarith
  have hl' : 1/2 < l := by linarith
  have hu' : l < 1 := by linarith
  have ht : |l| < 1 := by rwa [abs_of_pos hl0]
  have hp : 0 < (1:ℝ)/65 := by norm_num
  have hp' : (1:ℝ)/65 < 1 := by norm_num
  let P := bitMeasure (1/65)
  obtain ⟨h,h'⟩ := half_cross hd hl hu
  have H := regular P dig hl0.ne' ht
  have he : profile P dig l 1 < log l⁻¹ := by
    have hx := H.anti (show (2/3:ℝ) ∈ Set.Ici 0 by norm_num)
      (show (1:ℝ) ∈ Set.Ici 0 by simp) (by norm_num)
    simp only [ENNReal.ofReal_one] at hx
    exact hx.trans_lt h'
  obtain ⟨h1,h2⟩ := Renyi.nonexceptional hl' hu' hd
  have hs := (singularity P dig (l := l) (by rw [abs_of_pos hl0,inv_inv] : |l| = (l⁻¹)⁻¹)
    ((one_lt_inv₀ hl0).mpr hu') ha.inv h1 h2).mpr he.le
  refine ⟨h,hs,fun q hq hq' => ⟨_,?_,moment_dimension P dig hl0.ne' ht hq.le⟩,
    _,?_,binary_length hl' hu' ha hd hp hp'⟩
  · exact (low_strict P dig hl0.ne' ht hq hq').mpr (by rwa [abs_of_pos hl0])
  apply (supportExponent_gt_iff _ _ hl0.ne' ht ?_).mpr
  · rwa [abs_of_pos hl0]
  rw [abs_of_pos hl0]
  exact (binary_excess hl' hd hp hp').le

theorem five_sixths : StrictWindow (5/6) := by
  have h := Regularity.power_arithmetic (by norm_num : 0 < (5/6:ℝ)) (by norm_num)
    (n := 1) Nat.one_pos (r := 5/6) (by norm_num)
  exact strict_window (by norm_num) (by norm_num) h.1 h.2

#print axioms strict_window
#print axioms five_sixths

end
end Astra.Scenery
