import Renyi.LDimension

/-! # Inverse moments under products and changes of metric -/
open Real Filter Topology MeasureTheory Metric
open scoped ENNReal
namespace Astra.Low
open Orders Proximity
noncomputable section

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
variable {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {d e C D q r : ℝ}

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] in
lemma ball_prod (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (r : ℝ) (x : X) (y : Y) :
    (μ.prod ν).real (closedBall (x,y) r) =
      μ.real (closedBall x r) * ν.real (closedBall y r) := by
  have he : closedBall (x,y) r = closedBall x r ×ˢ closedBall y r := by
    ext ⟨u,v⟩
    simp only [Set.mem_prod,mem_closedBall,Prod.dist_eq,max_le_iff]
  rw [he,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

lemma Thick.prod (h : Thick μ) (k : Thick ν) : Thick (μ.prod ν) := by
  intro r hr
  obtain ⟨a,ha,hx⟩ := h r hr
  obtain ⟨b,hb,hy⟩ := k r hr
  refine ⟨a*b,mul_pos ha hb,(Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const (measurable_mass (μ.prod ν) r))).mpr ?_⟩
  filter_upwards [hx] with x h1
  filter_upwards [hy] with y h2
  rw [ball_prod]
  exact mul_le_mul h1 h2 hb.le measureReal_nonneg

lemma Thick.moment_prod (h : Thick μ) (k : Thick ν) (hq : q ≤ 1) (hr : 0 < r) :
    moment (μ.prod ν) q r = moment μ q r * moment ν q r := by
  rw [moment,integral_prod _ ((h.prod k).integrable hr hq)]
  simp only [ball_prod,mul_rpow measureReal_nonneg measureReal_nonneg,
    integral_const_mul,integral_mul_const,moment]

lemma Thick.dimension_prod (h : Thick μ) (k : Thick ν) (hq : q ≤ 1)
    (hd : HasLqDimension μ q d) (he : HasLqDimension ν q e) :
    HasLqDimension (μ.prod ν) q (d+e) := by
  unfold HasLqDimension
  rw [mul_add]
  refine (Tendsto.add hd he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [h.moment_prod k hq hr,log_mul (zero_lt_one.trans_le (h.one_le hr hq)).ne'
    (zero_lt_one.trans_le (k.one_le hr hq)).ne',add_div]

variable {f : X → Y}

omit [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma map_ball (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) (hd : 0 < D) (x : X) (r : ℝ) :
    μ.real (closedBall x (r/D)) ≤ (μ.map f).real (closedBall (f x) r) := by
  unfold Measure.real
  rw [Measure.map_apply hf measurableSet_closedBall]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  exact fun y hy => mem_closedBall.mpr ((ho y x).trans
    ((le_div_iff₀' hd).mp (mem_closedBall.mp hy)))

omit [BorelSpace X] in
lemma Thick.map (h : Thick μ) (hf : Measurable f)
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) (hd : 0 < D) : Thick (μ.map f) := by
  intro r hr
  obtain ⟨a,ha,hx⟩ := h (r/D) (div_pos hr hd)
  refine ⟨a,ha,(ae_map_iff hf.aemeasurable
    (measurableSet_le measurable_const (measurable_mass _ _))).mpr ?_⟩
  filter_upwards [hx] with x h1
  exact h1.trans (map_ball μ hf ho hd x r)

lemma Thick.squeeze (h : Thick μ) (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y)
    (hq : q ≤ 1) (hr : 0 < r) :
    moment μ q (C*r) ≤ moment (μ.map f) q r ∧ moment (μ.map f) q r ≤ moment μ q (r/D) := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hs := ((h.map hf ho hd).integrable hr hq).comp_measurable hf
  obtain ⟨a,ha,hx⟩ := h (r/D) (div_pos hr hd)
  unfold moment
  rw [integral_map hf.aemeasurable ((measurable_mass _ _).pow_const _).aestronglyMeasurable]
  constructor
  · refine integral_mono_ae (h.integrable (mul_pos hc hr) hq) hs ?_
    filter_upwards [hx] with x h1
    refine rpow_le_rpow_of_nonpos ((ha.trans_le h1).trans_le (map_ball μ hf ho hd x r))
      ?_ (sub_nonpos.mpr hq)
    unfold Measure.real
    rw [Measure.map_apply hf measurableSet_closedBall]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
    exact fun y hy => mem_closedBall.mpr ((hi y x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hc.le))
  refine integral_mono_ae hs (h.integrable (div_pos hr hd) hq) ?_
  filter_upwards [hx] with x h1
  exact rpow_le_rpow_of_nonpos (ha.trans_le h1) (map_ball μ hf ho hd x r) (sub_nonpos.mpr hq)

theorem Thick.biLipschitz (h : Thick μ) (hq : q ≤ 1) (he : HasLqDimension μ q d)
    (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) :
    HasLqDimension (μ.map f) q d := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (he.scale (inv_pos.mpr hd)) (he.scale hc) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with r hr hu
    rw [inv_mul_eq_div]
    exact log_flip (zero_lt_one.trans_le ((h.map hf ho hd).one_le hr hq))
      (h.squeeze hf hc hd hi ho hq hr).2 hr hu
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hu
  exact log_flip (zero_lt_one.trans_le (h.one_le (mul_pos hc hr) hq))
    (h.squeeze hf hc hd hi ho hq hr).1 hr hu

end
end Astra.Low
