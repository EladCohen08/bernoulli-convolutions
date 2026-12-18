import Renyi.RVSupportLevel

/-! # Variational formula for the local dimension seen by length -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open RandomSeries (transform harmonic_finite harmonic_below)
variable {h : ℝ≥0∞ → ℝ} {χ a q : ℝ}

/-- A line based at the point (0,1) lies below the geometric pressure
if it lies below the exact pressure up to order one. -/
lemma RegularProfile.line_one (H : RegularProfile h χ)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ a*t + discretePressure h χ t)
    (hq : 0 < q) : 1 ≤ a*q + metricPressure h χ q := by
  have ha : 1 ≤ a := by simpa [discretePressure] using hs 1 zero_lt_one le_rfl
  rcases lt_trichotomy q 1 with hq'|rfl|hq'
  · have hh := sub_pos.mpr hq'
    have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
    rw [metricPressure,← sub_le_iff_le_add',← div_le_iff₀' hh]
    apply le_ciInf
    intro u
    rw [div_le_iff₀' hh]
    rcases u.prop.1.eq_or_lt with hu|hu
    · simp only [← hu,sub_zero,zero_mul,add_zero,mul_one]
      linarith only [mul_le_mul_of_nonneg_right ha hq.le]
    let d := q+(1-q)*u
    have hd : 0 < d := add_pos hq (mul_pos hh hu)
    have ht := hs (q/d) (div_pos hq hd) (harmonic_below hq.le hq' hu).2.le
    rw [harmonic_finite hq.le hu]
    have h' := mul_le_mul_of_nonneg_left ht hd.le
    rw [discretePressure,mul_one,mul_add,mul_left_comm d a,mul_div_cancel₀ _ hd.ne',
      ← mul_assoc d (1-q/d),mul_sub,mul_one,mul_div_cancel₀ _ hd.ne'] at h'
    dsimp only [d] at h'
    linarith only [h']
  · simpa [metricPressure] using ha
  rw [H.above hq']
  linarith only [mul_le_mul_of_nonneg_right ha hq.le,
    le_max_left (1-q) (discretePressure h χ q)]

lemma RegularProfile.first_eq (H : RegularProfile h χ)
    (he : Bounds (metricPressure h χ) (endSlope h χ)) (hc : χ ≤ h 0)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ a*t + discretePressure h χ t)
    (hq : 0 < q) (hq' : q ≤ 1) (ht : a*q + discretePressure h χ q = 1) :
    firstSlope (metricPressure h χ) = a := by
  have h0 : metricPressure h χ 0 = 1 := by
    rw [metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,RandomSeries.transform_zero _ H.pos,
      min_eq_left ((one_le_div H.pos).mpr hc)]
  refine le_antisymm (ciSup_le fun t => (div_le_iff₀ t.prop).mpr ?_) ?_
  · linarith only [h0,H.line_one hs t.prop]
  apply le_trans _ (he.slope_le q hq)
  rw [le_div_iff₀ hq,h0]
  linarith only [H.below hq',ht]

end
end Astra.Multifractal
