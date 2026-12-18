import Renyi.Dimension
import Renyi.PlanarTransfer

/-! # Correlation dimensions of pairs of independent coordinates

Everything in this module uses the given metric, including the
Euclidean metric in the application to ℂ.
-/
open MeasureTheory Metric Real Filter Topology
open scoped ENNReal
namespace Astra.Proximity
noncomputable section

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

def closeMass (μ : Measure X) (r : ℝ) := ∫ x, μ.real (closedBall x r) ∂μ

def Dimension (μ : Measure X) (d : ℝ) : Prop :=
  Tendsto (fun r => log (closeMass μ r) / log r) (𝓝[>] 0) (𝓝 d)

lemma measurable_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ.real (closedBall x r)) := by
  let S := {p : X × X | dist p.2 p.1 ≤ r}
  have hs : MeasurableSet S :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal

lemma integrable_mass (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (fun x => μ.real (closedBall x r)) μ := by
  refine Integrable.of_bound (measurable_mass μ r).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

variable {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {d e C : ℝ}

omit [BorelSpace X] [SecondCountableTopology X] in
lemma nonneg (μ : Measure X) (r : ℝ) : 0 ≤ closeMass μ r :=
  integral_nonneg fun _ => measureReal_nonneg

theorem close_pos (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    0 < closeMass μ r := by
  refine lt_of_le_of_ne (nonneg μ r) fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => measureReal_nonneg) (integrable_mass μ r)).mp h.symm
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x,h1,h2⟩ := (hz.and hs).exists
  have hp := (Measure.mem_support_iff_forall _).mp h2 _ (closedBall_mem_nhds x hr)
  exact (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne' h1

lemma product (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (r : ℝ) :
    closeMass (μ.prod ν) r = closeMass μ r * closeMass ν r := by
  rw [closeMass,integral_prod _ (integrable_mass _ _)]
  have h (x : X) (y : Y) : (μ.prod ν).real (closedBall (x,y) r) =
      μ.real (closedBall x r) * ν.real (closedBall y r) := by
    have he : closedBall (x,y) r = closedBall x r ×ˢ closedBall y r := by
      ext ⟨u,v⟩
      simp only [Set.mem_prod,mem_closedBall,Prod.dist_eq,max_le_iff]
    rw [he,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  simp only [h,integral_const_mul,integral_mul_const,closeMass]

theorem Dimension.prod (hd : Dimension μ d) (he : Dimension ν e)
    :
    Dimension (μ.prod ν) (d+e) := by
  refine (Tendsto.add hd he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [product,log_mul (close_pos μ hr).ne' (close_pos ν hr).ne',add_div]

lemma mass_map_le (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) (h : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (hc : 0 < C) (r : ℝ) :
    closeMass (μ.map f) r ≤ closeMass μ (C*r) := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  rw [closeMass,integral_map hf.aemeasurable (measurable_mass _ _).aestronglyMeasurable]
  apply integral_mono ((integrable_mass (μ.map f) _).comp_measurable hf)
    (integrable_mass _ _)
  intro x
  dsimp only [Function.comp_apply]
  rw [measureReal_def,Measure.map_apply hf measurableSet_closedBall]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  exact fun y hy => mem_closedBall.mpr ((h y x).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hc.le))

lemma mass_le_map (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : Measurable f) (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y)
    (hc : 0 < C) (r : ℝ) :
    closeMass μ (r/C) ≤ closeMass (μ.map f) r := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  unfold closeMass
  rw [integral_map hf.aemeasurable (measurable_mass _ _).aestronglyMeasurable]
  apply integral_mono (integrable_mass _ _) ((integrable_mass (μ.map f) _).comp_measurable hf)
  intro x
  dsimp only [Function.comp_apply]
  unfold Measure.real
  rw [Measure.map_apply hf measurableSet_closedBall]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  exact fun y hy => mem_closedBall.mpr ((h y x).trans ((le_div_iff₀' hc).mp
    (mem_closedBall.mp hy)))

end
end Astra.Proximity
