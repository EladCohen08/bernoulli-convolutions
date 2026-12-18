import Renyi.Nearby

/-! # Squeezing the logarithmic average between nearby power averages -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Low
open Orders
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {s r q : ℝ}

def meanLog (μ : Measure X) (r : ℝ) := ∫ x, log (μ.real (closedBall x r)) ∂μ

lemma Thick.log_integrable (h : Thick μ) (hr : 0 < r) :
    Integrable (fun x => log (μ.real (closedBall x r))) μ := by
  obtain ⟨a,ha,he⟩ := h r hr
  refine Integrable.of_bound ((Proximity.measurable_mass μ r).log).aestronglyMeasurable
    (-log a) ?_
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs,abs_of_nonpos (log_nonpos measureReal_nonneg measureReal_le_one)]
  exact neg_le_neg (log_le_log ha hx)

lemma Thick.all_moments (h : Thick μ) (hr : 0 < r) (q : ℝ) :
    Integrable (fun x => μ.real (closedBall x r) ^ (q-1)) μ ∧ 0 < moment μ q r := by
  rcases le_or_gt q 1 with hq|hq
  · exact ⟨h.integrable hr hq,zero_lt_one.trans_le (h.one_le hr hq)⟩
  exact ⟨moment_integrable _ hq _,moment_pos _ hq hr⟩

lemma Thick.log_bound (h : Thick μ) (hr : 0 < r) (q : ℝ) :
    (q-1) * meanLog μ r ≤ log (moment μ q r) := by
  obtain ⟨a,ha,he⟩ := h r hr
  obtain ⟨hi,hp⟩ := h.all_moments hr q
  have hh : (∫ x, (q-1)*log (μ.real (closedBall x r)) - log (moment μ q r) ∂μ) ≤
      ∫ x, μ.real (closedBall x r)^(q-1) / moment μ q r - 1 ∂μ := by
    refine integral_mono_ae (((h.log_integrable hr).const_mul _).sub (integrable_const _))
      ((hi.div_const _).sub (integrable_const _)) ?_
    filter_upwards [he] with x hx
    have ht := ha.trans_le hx
    have ht' := rpow_pos_of_pos ht (q-1)
    have hh := log_le_sub_one_of_pos (div_pos ht' hp)
    rwa [log_div ht'.ne' hp.ne',log_rpow ht] at hh
  rw [integral_sub ((h.log_integrable hr).const_mul _) (integrable_const _),
    integral_sub (hi.div_const _) (integrable_const _),integral_const_mul,integral_div,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hh
  change (q-1)*meanLog μ r - log (moment μ q r) ≤ moment μ q r / moment μ q r - 1 at hh
  rw [div_self hp.ne',sub_self] at hh
  exact sub_nonpos.mp hh

theorem Nearby.information (h : Nearby μ s) (ht : Thick μ) :
    RandomSeries.HasInformationDimension μ s := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨q,d,hq,hd,he⟩ := h.high b hb
    have hh := mul_lt_mul_of_pos_left hd (sub_pos.mpr hq)
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds,(show Tendsto _ _ _ from he).eventually
      (eventually_gt_nhds hh)] with r hr hu h1
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hq.le)
    rw [← mul_div_assoc]
    exact h1.trans_le (div_le_div_of_nonpos_of_le (log_neg hr hu).le (ht.log_bound hr q))
  obtain ⟨q,d,_,hq,hd,he⟩ := h.low b hb
  have hh := mul_lt_mul_of_neg_left hd (sub_neg.mpr hq)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds,(show Tendsto _ _ _ from he).eventually
    (eventually_gt_nhds hh)] with r hr hu h1
  by_contra! hh'
  have h2 := mul_le_mul_of_nonpos_left hh' (sub_nonpos.mpr hq.le)
  rw [← mul_div_assoc] at h2
  exact h1.not_ge ((div_le_div_of_nonpos_of_le (log_neg hr hu).le (ht.log_bound hr q)).trans h2)

end
end Astra.Low
#print axioms Astra.Low.Nearby.information
