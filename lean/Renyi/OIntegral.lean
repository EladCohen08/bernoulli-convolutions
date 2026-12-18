import Renyi.OExact
import Renyi.PlanarDimension

/-! # Ball integrals and Rényi dimension for Borel probabilities -/
open MeasureTheory Metric Real Filter Topology
open scoped ENNReal
namespace Astra.Orders
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {q d : ℝ}

/-- The order-q average of ball masses, computed in the given metric. -/
def moment (μ : Measure X) (q r : ℝ) := ∫ x, μ.real (closedBall x r) ^ (q-1) ∂μ

/-- Rényi dimension as an actual limit over all positive real radii. -/
def HasLqDimension (μ : Measure X) (q d : ℝ) : Prop :=
  Tendsto (fun r => log (moment μ q r) / log r) (𝓝[>] 0) (𝓝 ((q-1)*d))

omit [BorelSpace X] [SecondCountableTopology X] in
theorem dimension_iff (μ : Measure X) (hq : 1 < q) :
    HasLqDimension μ q d ↔
      Tendsto (fun r => log (moment μ q r) / ((q-1)*log r)) (𝓝[>] 0) (𝓝 d) := by
  have hp := (sub_pos.mpr hq).ne'
  constructor
  · intro h
    have hh := h.div_const (q-1)
    rw [mul_div_cancel_left₀ _ hp] at hh
    exact hh.congr fun r => by simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  intro h
  exact (h.const_mul (q-1)).congr fun r => by field_simp

variable (μ : Measure X) [IsProbabilityMeasure μ]

lemma moment_integrable (hq : 1 < q) (r : ℝ) :
    Integrable (fun x => μ.real (closedBall x r) ^ (q-1)) μ := by
  refine Integrable.of_bound ((Proximity.measurable_mass μ r).pow_const _).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (rpow_nonneg measureReal_nonneg _)]
    exact rpow_le_one measureReal_nonneg measureReal_le_one (by linarith)

lemma moment_pos (hq : 1 < q) {r : ℝ} (hr : 0 < r) : 0 < moment μ q r := by
  have hn (x) : 0 ≤ μ.real (closedBall x r)^(q-1) := rpow_nonneg measureReal_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn)
    (moment_integrable μ hq r)).mp h.symm
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x,h1,h2⟩ := (hz.and hs).exists
  have hp := (Measure.mem_support_iff_forall _).mp h2 _ (closedBall_mem_nhds x hr)
  exact (rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)) (q-1)).ne' h1

lemma moment_one (hq : 1 < q) (r : ℝ) : moment μ q r ≤ 1 := by
  have hh := integral_mono (moment_integrable μ hq r) (integrable_const (μ := μ) (1:ℝ))
    (fun _ => rpow_le_one measureReal_nonneg measureReal_le_one (sub_nonneg.mpr hq.le))
  simpa only [moment,integral_const,probReal_univ,one_smul] using hh

lemma moment_mono (hq : 1 < q) : Monotone (moment μ q) := by
  intro r s h
  refine integral_mono (moment_integrable μ hq _) (moment_integrable μ hq _) (fun x =>
    rpow_le_rpow measureReal_nonneg ?_ (sub_nonneg.mpr hq.le))
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (closedBall_subset_closedBall h))

end
end Astra.Orders
