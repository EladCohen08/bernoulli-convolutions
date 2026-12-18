import Renyi.RVLength

/-! # When the exponent at a typical point for length exceeds one -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

theorem supportExponent_ge (hl : l ≠ 0) (hu : |l| < 1)
    (hc : log |l|⁻¹ ≤ profile p d l 0) : 1 ≤ supportExponent p d l := by
  have h := (full_bounds p d hl hu).slope_le 1 zero_lt_one
  have h0 : pressure p d l 0 = 1 := by
    rw [pressure,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      transform_zero _ (Low.gap_pos hl hu),min_eq_left ((one_le_div (Low.gap_pos hl hu)).mpr hc)]
  rwa [h0,show pressure p d l 1 = 0 by simp [pressure,metricPressure],sub_zero,div_one] at h

theorem supportExponent_le (hl : l ≠ 0) (hu : |l| < 1)
    (hc : log |l|⁻¹ ≤ profile p d l 1) : supportExponent p d l ≤ 1 := by
  have H := regular p d hl hu
  have h0 : pressure p d l 0 = 1 := by
    rw [pressure,metricPressure,sub_zero,one_mul,H.low_full hc le_rfl zero_le_one]
  refine ciSup_le fun t => (div_le_iff₀ t.prop).mpr ?_
  have ht : 1-(t:ℝ) ≤ pressure p d l t := H.ambient_lower hc t.prop
  linarith only [h0,ht]

/-- At equality the support exponent equals one, including the singular critical case. -/
theorem supportExponent_gt_iff (hl : l ≠ 0) (hu : |l| < 1)
    (hc : log |l|⁻¹ ≤ profile p d l 0) :
    1 < supportExponent p d l ↔ profile p d l 1 < log |l|⁻¹ := by
  refine ⟨fun h => lt_of_not_ge (fun he => h.not_ge (supportExponent_le p d hl hu he)),?_⟩
  intro h
  have hχ := Low.gap_pos hl hu
  have he : transform (profile p d l) (log |l|⁻¹) 1 < 1 := by
    rw [transform_one _ hχ]
    exact (min_le_right _ _).trans_lt ((div_lt_one hχ).mpr h)
  obtain ⟨t,y,ht,ht',hy,hd⟩ := (full p d hl hu).2.nearby.low 1 he
  have hm := moment_dimension p d hl hu ht.le
  have hh := tendsto_nhds_unique (moment_mesh hd) (moment_mesh hm)
  have h0 : pressure p d l 0 = 1 := by
    rw [pressure,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      transform_zero _ hχ,min_eq_left ((one_le_div hχ).mpr hc)]
  apply lt_of_lt_of_le _ ((full_bounds p d hl hu).slope_le t ht)
  rw [lt_div_iff₀ ht,h0,pressure,metricPressure,← hh]
  linarith only [mul_lt_mul_of_pos_left hy (sub_pos.mpr ht')]

end
end Astra.RandomSeries
