import Renyi.OIntegral

/-! # Product and change of metric rules for ball moments -/
open Real MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace Astra.Orders
open Proximity
noncomputable section

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

variable {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {d e C q : ℝ}

lemma moment_prod (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hq : 1 < q) (r : ℝ) :
    moment (μ.prod ν) q r = moment μ q r * moment ν q r := by
  rw [moment,integral_prod _ (moment_integrable _ hq _)]
  have h (x : X) (y : Y) : (μ.prod ν).real (closedBall (x,y) r) =
      μ.real (closedBall x r) * ν.real (closedBall y r) := by
    have he : closedBall (x,y) r = closedBall x r ×ˢ closedBall y r := by
      ext ⟨u,v⟩
      simp only [Set.mem_prod,mem_closedBall,Prod.dist_eq,max_le_iff]
    rw [he,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  simp only [h,Real.mul_rpow (measureReal_nonneg) (measureReal_nonneg),integral_const_mul,integral_mul_const,moment]

theorem HasLqDimension.prod (hq : 1 < q) (hd : HasLqDimension μ q d) (he : HasLqDimension ν q e)
    : HasLqDimension (μ.prod ν) q (d+e) := by
  unfold HasLqDimension
  rw [mul_add]
  refine (Tendsto.add hd he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [moment_prod _ _ hq,log_mul (moment_pos μ hq hr).ne' (moment_pos ν hq hr).ne',add_div]

lemma moment_map_le (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) (h : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (hc : 0 < C) (hq : 1 < q) (r : ℝ) :
    moment (μ.map f) q r ≤ moment μ q (C*r) := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  rw [moment,integral_map hf.aemeasurable ((measurable_mass _ _).pow_const _).aestronglyMeasurable]
  apply integral_mono ((moment_integrable (μ.map f) hq _).comp_measurable hf)
    (moment_integrable _ hq _)
  intro x
  dsimp only [Function.comp_apply]
  rw [measureReal_def,Measure.map_apply hf measurableSet_closedBall]
  refine rpow_le_rpow (ENNReal.toReal_nonneg) ?_ (sub_nonneg.mpr hq.le)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  exact fun y hy => mem_closedBall.mpr ((h y x).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hc.le))

lemma moment_le_map (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y)
    (hc : 0 < C) (hq : 1 < q) (r : ℝ) :
    moment μ q (r/C) ≤ moment (μ.map f) q r := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  unfold moment
  rw [integral_map hf.aemeasurable ((measurable_mass _ _).pow_const _).aestronglyMeasurable]
  apply integral_mono (moment_integrable _ hq _) ((moment_integrable (μ.map f) hq _).comp_measurable hf)
  intro x
  dsimp only [Function.comp_apply]
  unfold Measure.real
  rw [Measure.map_apply hf measurableSet_closedBall]
  refine rpow_le_rpow (ENNReal.toReal_nonneg) ?_ (sub_nonneg.mpr hq.le)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  exact fun y hy => mem_closedBall.mpr ((h y x).trans ((le_div_iff₀' hc).mp
    (mem_closedBall.mp hy)))

variable {D : ℝ}

omit [IsProbabilityMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
lemma HasLqDimension.scale (h : HasLqDimension μ q d) (hc : 0 < C) :
    Tendsto (fun r => log (moment μ q (C*r)) / log r) (𝓝[>] 0) (𝓝 ((q-1)*d)) := by
  have ht : Tendsto (fun r => C*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).const_mul C
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hc hr
  have hh := (tendsto_log_nhdsGT_zero.const_div_atBot (log C)).add_const 1
  rw [zero_add] at hh
  have hw := (Tendsto.comp h ht).mul hh
  rw [mul_one] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds),
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hu hl
  have hr' : 0 < r := hr
  have h1 := (log_neg hr' hl).ne
  have h2 := (log_neg (mul_pos hc hr') hu).ne
  dsimp only [Function.comp_apply]
  rw [show log C / log r + 1 = log (C*r) / log r by
    rw [log_mul hc.ne' hr'.ne',add_div,div_self h1]]
  field_simp

theorem HasLqDimension.biLipschitz (hq : 1 < q) (h : HasLqDimension μ q d)
    {f : X → Y} (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) :
    HasLqDimension (μ.map f) q d := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.scale hc) (h.scale (inv_pos.mpr hd)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with r hr hu
    exact log_flip (moment_pos _ hq hr) (moment_map_le μ hf hi hc hq r) hr hu
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hu
  rw [inv_mul_eq_div]
  exact log_flip (moment_pos _ hq (div_pos hr hd)) (moment_le_map μ hf ho hd hq r) hr hu

end
end Astra.Orders
