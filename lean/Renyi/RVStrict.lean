import Renyi.RVGap

/-! # The threshold for full dimension is common to all strictly positive low orders -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

lemma pressure_strict {P : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ici 0) P) (h0 : P 0 ≤ 1)
    (h1 : P 1 = 0) {t : ℝ} (ht : 0 < t) (hu : t < 1) (h : P t < 1-t)
    (hq : 0 < q) (hq' : q < 1) : P q < 1-q := by
  by_contra! he
  rcases lt_trichotomy q t with hx|rfl|hx
  · have ha := hc.slope_mono_adjacent (le_refl (0:ℝ)) ht.le hq hx
    have hb : -1 ≤ (P q-P 0)/(q-0) := (le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)
    have hd := (le_div_iff₀ (sub_pos.mpr hx)).mp (hb.trans ha)
    linarith
  · exact h.not_ge he
  have ha := hc.slope_mono_adjacent ht.le (zero_le_one : (0:ℝ) ≤ 1) hx hq'
  have hb : -1 < (P q-P t)/(q-t) := (lt_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith)
  have hd := (lt_div_iff₀ (sub_pos.mpr hq')).mp (hb.trans_le ha)
  linarith

theorem low_strict (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 < q) (hq' : q < 1) :
    transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal q) < 1 ↔
      profile p d l 1 < log |l|⁻¹ := by
  have H := regular p d hl hu
  refine ⟨fun h => lt_of_not_ge fun h' => h.ne (H.low_full h' hq.le hq'.le),fun h => ?_⟩
  have he : transform (profile p d l) (log |l|⁻¹) 1 < 1 := by
    rw [transform_one _ H.pos]
    exact (min_le_right _ _).trans_lt ((div_lt_one H.pos).mpr h)
  obtain ⟨t,y,ht,ht',hy,hd⟩ := (full p d hl hu).2.nearby.low 1 he
  have hh := tendsto_nhds_unique (moment_mesh hd) (moment_mesh (moment_dimension p d hl hu ht.le))
  have h0 : pressure p d l 0 ≤ 1 := by simpa [pressure,metricPressure] using H.cap 0
  have hs : pressure p d l t < 1-t := by
    rw [pressure,metricPressure,← hh]
    linarith only [mul_lt_mul_of_pos_left hy (sub_pos.mpr ht')]
  have hx := pressure_strict (pressure_convex p d hl hu) h0
    (by simp [pressure,metricPressure]) ht ht' hs hq hq'
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact hx) (sub_nonneg.mpr hq'.le)

end
end Astra.RandomSeries
