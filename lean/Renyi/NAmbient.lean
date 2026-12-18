import Renyi.NBall
import Renyi.NZoom

/-! # The ambient and symbolic upper bounds for order-q dimension -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M r q b : ℝ}

lemma ambient_moment (hm : 0 ≤ M) (hM : μ.real {x | |x| ≤ M} = 1)
    (hr : 0 < r) (hu : r ≤ 1) (hq : 1 < q) :
    (1/2:ℝ) * (r/(2*(2*M+1)))^(q-1) ≤ moment μ q r := by
  let u := r/(2*(2*M+1))
  have hp : 0 < u := by unfold u; positivity
  let S := {x | u ≤ μ.real (closedBall x r)}
  have hs : MeasurableSet S :=
    measurableSet_le measurable_const (Proximity.measurable_mass μ r)
  have h : 1/2 ≤ μ.real S := by
    let T := {x | |x| ≤ M ∧ μ.real (closedBall x r) < u}
    have ht : μ.real T ≤ 1/2 := by
      refine (light_interval μ hm hr hu hp).trans_eq ?_
      unfold u
      field_simp
    have he : {x | |x| ≤ M} ⊆ S ∪ T :=
      fun x hx => (le_or_gt u (μ.real (closedBall x r))).imp_right (fun hh => ⟨hx,hh⟩)
    have hv := (measureReal_mono he (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  refine (mul_le_mul_of_nonneg_right h (rpow_nonneg hp.le (q-1))).trans ?_
  rw [← smul_eq_mul,← integral_indicator_const _ hs]
  refine integral_mono ((integrable_const _).indicator hs) (moment_integrable μ hq r) (fun x => ?_)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact rpow_le_rpow hp.le hx (sub_nonneg.mpr hq.le)
  rw [Set.indicator_of_notMem hx]
  exact rpow_nonneg measureReal_nonneg _

lemma moment_upper (hm : 0 ≤ M) (hM : μ.real {x | |x| ≤ M} = 1)
    (hq : 1 < q) (hb : q-1 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), log (moment μ q r) / log r < b := by
  let c := 2*(2*M+1)
  have hp : 0 < c := by unfold c; positivity
  have h1 := (tendsto_log_nhdsGT_zero.const_div_atBot (log (1/2)-(q-1)*log c)).add_const (q-1)
  rw [zero_add] at h1
  filter_upwards [h1.eventually (eventually_lt_nhds hb),self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r ht hr hu
  have hr' : 0 < r := hr
  have he := log_le_log (mul_pos (by norm_num : (0:ℝ)<1/2) (rpow_pos_of_pos (div_pos hr' hp) _))
    (ambient_moment hm hM hr' hu.le hq)
  rw [log_mul (by norm_num) (by positivity),log_rpow (div_pos hr' hp),log_div hr'.ne' hp.ne'] at he
  refine lt_of_le_of_lt ?_ ht
  rw [div_le_iff_of_neg (log_neg hr' hu),add_mul,div_mul_cancel₀ _ (log_neg hr' hu).ne]
  linarith

namespace Path
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} [IsProbabilityMeasure P]

lemma full_box (P : Measure Ω) [IsProbabilityMeasure P] :
    (U.image P).real {x | |x| ≤ 1/(1-l)} = 1 := by
  rw [measureReal_def,image,Measure.map_apply U.measurable_project
    (show MeasurableSet {x : ℝ | |x| ≤ 1/(1-l)} from measurableSet_le measurable_id.abs measurable_const)]
  have hh : U.project ⁻¹' {x | |x| ≤ 1/(1-l)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have h := U.tail 0 x
    rw [show U.code.read 0 x = 0 by change Many.partialSum U.A l 0 (U.symbols x) = 0; simp [Many.partialSum],
      Real.dist_eq,sub_zero,pow_zero,mul_one] at h
    exact h
  rw [hh,measure_univ,ENNReal.toReal_one]

lemma symbolic_upper (hq : 1 < q)
    (hr : Tendsto (fun n : ℕ => U.code.R P q n / n) atTop (𝓝 (U.code.hq P q)))
    (hb : (q-1)*min 1 (U.code.hq P q / (-log l)) < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), log (moment (U.image P) q r) / log r < b := by
  have hp := one_div_pos.mpr (sub_pos.mpr U.lt)
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hq.le),mul_one,min_lt_iff] at hb
  rcases hb with ha|ha
  · exact moment_upper hp.le (U.full_box P) hq ha
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one U.pos.le U.lt).const_mul (2*(1/(1-l)))
  rw [mul_zero] at ht
  have hz : Tendsto (fun n : ℕ => -log (U.code.Z P q n) / n) atTop
      (𝓝 ((q-1)*U.code.hq P q)) := by
    refine (hr.const_mul (q-1)).congr fun n => ?_
    unfold Code.R
    rw [← mul_div_assoc,mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  rw [← mul_div_assoc] at ha
  exact zoom_upper (fun n => mul_pos hc (pow_pos U.pos n)) ht
    (moment_mono _ hq) (moment_one _ hq) (U.moment_own P hq) (U.code.zpos P q)
    hz (scale_decay U.pos hc) (neg_pos.mpr (log_neg U.pos U.lt)) ha

end Path
end
end Astra.Stationary
