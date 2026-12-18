import Renyi.Deviations
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # A local dimension at almost every point, along all positive radii -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical ENNReal
namespace Astra.Low
open Square
open RandomSeries (Concentrates ExactDimensional)
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {s : ℝ}

def scale (n : ℕ) := exp (-(n:ℝ))

lemma scale_pos (n : ℕ) : 0 < scale n := exp_pos _

lemma scale_limit : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop,
      Eventually.of_forall scale_pos⟩

omit [SecondCountableTopology X] [BorelSpace X] in
lemma typical_at_scales (hc : Concentrates μ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, |exponent μ (scale n) x - s| < ε := by
  let E := fun n => {x | ε ≤ |exponent μ (scale n) x - s|}
  obtain ⟨c,hc',h⟩ := hc ε he
  have hs : Summable (fun n => μ.real (E n)) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one
      (exp_pos (-c)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hc'))) ?_
    filter_upwards [scale_limit.eventually h] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg,← exp_nat_mul,show (n:ℝ) * (-c) = -(n:ℝ)*c by ring,
      ← log_exp (-(n:ℝ)),← rpow_def_of_pos (exp_pos _)]
    exact hn
  have hsum := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hsum
  have hf : (∑' n, μ (E n)) ≠ ⊤ := by rw [← hsum]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hf] with x hx
  filter_upwards [hx] with n hn
  exact lt_of_not_ge hn

omit [SecondCountableTopology X] [BorelSpace X] in
lemma typical_limit (hc : Concentrates μ s) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => exponent μ (scale n) x) atTop (𝓝 s) := by
  have hh := ae_all_iff.mpr (fun i : ℕ => typical_at_scales hc
    (by positivity : 0 < 1 / ((i:ℝ)+1)))
  filter_upwards [hh] with x hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (eventually_lt_nhds he)).exists
  filter_upwards [hx i] with n hn
  rw [Real.dist_eq]
  exact hn.trans hi

omit [BorelSpace X] in
theorem exact_of_concentrates (hc : Concentrates μ s) : ExactDimensional μ s := by
  filter_upwards [typical_limit hc,(Measure.support_mem_ae (μ := μ))] with x hx hx'
  have hz (n) : 0 < μ.real (closedBall x (scale n)) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp hx' _
      (closedBall_mem_nhds x (scale_pos n))).ne' (measure_ne_top _ _)
  have hy : Tendsto (fun n : ℕ => -log (scale n)/n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [scale,log_exp,neg_neg,div_self (by positivity)]
  have hxx : Tendsto (fun n : ℕ => -log (μ.real (closedBall x (scale n)))/n)
      atTop (𝓝 s) := by
    refine hx.congr fun n => ?_
    rw [exponent,scale,log_exp,div_neg,neg_div]
  simpa only [div_one] using zoom_limit scale_pos (tendsto_nhdsWithin_iff.mp scale_limit).1
    (f := fun r => μ.real (closedBall x r))
    (fun _ _ h => measureReal_mono (closedBall_subset_closedBall h))
    hz (fun _ => measureReal_le_one) hxx hy zero_lt_one

theorem Nearby.exact (h : Nearby μ s) (ht : Thick μ) : ExactDimensional μ s :=
  exact_of_concentrates (h.concentrates ht)

end
end Astra.Low
#print axioms Astra.Low.exact_of_concentrates
