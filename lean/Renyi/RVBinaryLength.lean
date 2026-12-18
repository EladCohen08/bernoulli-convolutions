import Renyi.RVBinary
import Renyi.RVInterval
import Renyi.RVGap

/-! # The Lebesgue-typical dimension on the entire binary interval -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density RandomSeries
variable {p r q l : ℝ}


lemma binary_one (hd : NoOverlap l) (hp : 0 < p) (hu : p < 1) :
    profile (bitMeasure p) dig l 1 = binEntropy p := by
  rw [profile_eq (bitCoordinates hp hu),Low.rates,ite_eq_right ENNReal.one_ne_top,ite_eq_left rfl]
  exact Overlap.rate_distinct hd hp hu

theorem binary_length (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo 0 (1/(1-l))),
      x ∈ level (bernoulliConv l p) (supportExponent (bitMeasure p) dig l) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨h1,h2⟩ := Renyi.nonexceptional hl hu hd
  have h := (length_dimension (bitMeasure p) dig (by rw [abs_of_pos hl0,inv_inv] : |l| = (l⁻¹)⁻¹)
    ((one_lt_inv₀ hl0).mpr hu) ha.inv h1 h2 (binary_excess hl hd hp hp')).2
  have he : Many.law (Renyi.binary hp hp') l = distribution (bitMeasure p) dig l :=
    Renyi.binary_law _ hp hp'
  have hsub := interval_support (Renyi.binary hp hp') hl hu
  rw [he] at hsub
  exact ae_mono (Measure.restrict_mono hsub le_rfl) h

theorem biased_length (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1)
    (h : (p ≤ r ∧ r < 1/2) ∨ (1/2 < r ∧ r ≤ p)) (he : binEntropy r = log l⁻¹) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo 0 (1/(1-l))),
      x ∈ level (bernoulliConv l p) (crossEntropy r p / log l⁻¹) := by
  rw [← binary_exponent hl hu hd hp hp' hr hr' h he]
  exact binary_length hl hu ha hd hp hp'

theorem central_length (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (h : log l⁻¹ ≤ binEntropy p) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo 0 (1/(1-l))), x ∈ level (bernoulliConv l p) 1 := by
  have hl0 : 0 < l := by linarith
  have ht : |l| < 1 := by rwa [abs_of_pos hl0]
  have he : supportExponent (bitMeasure p) dig l = 1 := by
    apply le_antisymm (supportExponent_le _ _ hl0.ne' ht ?_) (supportExponent_ge _ _ hl0.ne' ht ?_)
    · rwa [abs_of_pos hl0,binary_one hd hp hp']
    rw [abs_of_pos hl0]
    exact (binary_excess hl hd hp hp').le
  have H := binary_length hl hu ha hd hp hp'
  rw [he] at H
  exact H

#print axioms biased_length
#print axioms central_length

end
end Astra.Scenery
