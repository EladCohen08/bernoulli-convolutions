import Renyi.RVBinaryCost

/-! # Explicit dual formula for binary convolutions without exact collisions -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density RandomSeries
variable {p r q l : ℝ}


def bitCoordinates (hp : 0 < p) (hu : p < 1) : Many.Coordinates (bitMeasure p) dig :=
  ⟨Renyi.binary hp hu,0,1,zero_lt_one,fun i => by
    rw [measureReal_def,bitMeasure_singleton hp.le hu.le,ENNReal.toReal_ofReal (wt_pos hp hu i).le]
    rfl,fun i => by simp [Renyi.binary]⟩

lemma binary_rate (hd : NoOverlap l) (hp : 0 < p) (hu : p < 1) (hq : 0 ≤ q) (he : q ≠ 1) :
    profile (bitMeasure p) dig l (ENNReal.ofReal q) =
      -log (p^q + (1-p)^q) / (q-1) := by
  rw [profile_eq (bitCoordinates hp hu),Low.rates_finite _ _ hq he]
  exact Renyi.binary_h hd hp hu q

lemma binary_zero (hd : NoOverlap l) (hp : 0 < p) (hu : p < 1) :
    profile (bitMeasure p) dig l 0 = log 2 := by
  simpa [one_add_one_eq_two] using binary_rate hd hp hu le_rfl zero_ne_one

lemma binary_pressure (hd : NoOverlap l) (hp : 0 < p) (hu : p < 1) {χ : ℝ}
    (hχ : 0 < χ) (hq : 0 ≤ q) :
    discretePressure (profile (bitMeasure p) dig l) χ q * χ = log (p^q + (1-p)^q) := by
  by_cases he : q = 1
  · simp [he,discretePressure]
  rw [discretePressure,binary_rate hd hp hu hq he,mul_assoc,div_mul_cancel₀ _ hχ.ne',
    show 1-q = -(q-1) by ring]
  field_simp [sub_ne_zero.mpr he]

lemma binary_excess (hl : 1/2 < l) (hd : NoOverlap l) (hp : 0 < p) (hu : p < 1) :
    log l⁻¹ < profile (bitMeasure p) dig l 0 := by
  have hl0 : 0 < l := by linarith
  rw [binary_zero hd hp hu]
  exact log_lt_log (by positivity) ((inv_lt_iff_one_lt_mul₀ hl0).mpr (by linarith))

theorem binary_exponent (hl : 1/2 < l) (hl' : l < 1) (hd : NoOverlap l)
    (hp : 0 < p) (hu : p < 1) (hr : 0 < r) (hr' : r < 1)
    (h : (p ≤ r ∧ r < 1/2) ∨ (1/2 < r ∧ r ≤ p)) (he : binEntropy r = log l⁻¹) :
    supportExponent (bitMeasure p) dig l = crossEntropy r p / log l⁻¹ := by
  have hl0 : 0 < l := by linarith
  have ht : |l| < 1 := by rwa [abs_of_pos hl0]
  have hχ := log_pos ((one_lt_inv₀ hl0).mpr hl')
  obtain ⟨t,ht0,ht1,htc⟩ := cross_contact hp hu hr hr' h
  have H := regular (bitMeasure p) dig hl0.ne' ht
  have B := full_bounds (bitMeasure p) dig hl0.ne' ht
  unfold supportExponent pressure
  unfold pressure at B
  rw [abs_of_pos hl0] at H B ⊢
  refine H.first_eq B (binary_excess hl hd hp hu).le ?_ ht0 ht1 ?_
  · intro s hs _
    apply le_of_mul_le_mul_right _ hχ
    rw [add_mul,binary_pressure hd hp hu hχ hs.le,one_mul,mul_right_comm,div_mul_cancel₀ _ hχ.ne']
    linarith only [cross_bound hp hu hr hr' s,he]
  apply mul_right_cancel₀ hχ.ne'
  rw [add_mul,binary_pressure hd hp hu hχ ht0.le,one_mul,mul_right_comm,div_mul_cancel₀ _ hχ.ne']
  linarith only [htc,he]

end
end Astra.Scenery
