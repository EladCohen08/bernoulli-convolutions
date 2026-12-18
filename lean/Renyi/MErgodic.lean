import Renyi.MMean
import Renyi.MSigned
import Mathlib.Dynamics.Ergodic.Function

/-! # Stationarity, ergodicity and the dimension of the distribution -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Low (scale scale_pos scale_limit)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} {l s : ℝ}

lemma Code.invariant (C : Code T) (hT : MeasurePreserving T P P) :
    C.localRate P ∘ T =ᵐ[P] C.localRate P := by
  have hj : Integrable (fun x => C.localRate P (T x)) P := by
    have h : Integrable (C.localRate P) (P.map T) := by rw [hT.map_eq]; exact C.integrable_rate P
    exact h.comp_measurable hT.measurable
  have hn : 0 ≤ᵐ[P] fun x => C.localRate P x - C.localRate P (T x) := by
    filter_upwards [C.rate_shift hT] with x hx
    exact sub_nonneg.mpr (by simpa using hx 1)
  have h := C.integrable_rate P
  have he : (∫ x, C.localRate P x - C.localRate P (T x) ∂P) = 0 := by
    rw [integral_sub h hj,← integral_map hT.measurable.aemeasurable
      (C.localRate_meas P).aestronglyMeasurable,hT.map_eq,sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (h.sub hj)).mp he] with x hx
  exact (sub_eq_zero.mp hx).symm

lemma Code.constant (C : Code T) (hT : Ergodic T P) :
    ∀ᵐ x ∂P, C.localRate P x = ∫ y, C.localRate P y ∂P := by
  obtain ⟨a,ha⟩ := hT.ae_eq_const_of_ae_eq_comp_ae
    (C.localRate_meas P).aestronglyMeasurable (C.invariant hT.1)
  rw [integral_congr_ae ha]
  filter_upwards [ha] with x hx
  simpa [Function.const] using hx

lemma dimension_ae {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ᵐ x ∂P, LocalDimension (P.map f) (f x) s) :
    ∀ᵐ z ∂P.map f, LocalDimension (P.map f) z s := by
  let μ := P.map f
  have : IsProbabilityMeasure μ :=
    ⟨by rw [show μ = P.map f from rfl,Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have h0 : ∀ᵐ z ∂P.map f, Tendsto (fun n => Low.exponent μ (scale n) z) atTop (𝓝 s) := by
    have hm (n) : Measurable (Low.exponent μ (scale n)) :=
      (Proximity.measurable_mass μ (scale n)).log.div_const _
    refine (ae_map_iff hf.aemeasurable (measurableSet_tendsto (𝓝 s) hm)).mpr ?_
    filter_upwards [h] with x hx
    unfold LocalDimension at hx
    exact hx.comp scale_limit
  filter_upwards [h0,(Measure.support_mem_ae (μ := μ))] with z hz hs
  have hp (n) : 0 < μ.real (closedBall z (scale n)) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).mp hs _
      (closedBall_mem_nhds z (scale_pos n))).ne' (measure_ne_top _ _)
  have hy : Tendsto (fun n : ℕ => -log (scale n)/n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [scale,log_exp,neg_neg,div_self (by positivity)]
  have hx : Tendsto (fun n : ℕ => -log (μ.real (closedBall z (scale n)))/n)
      atTop (𝓝 s) := by
    refine hz.congr fun n => ?_
    rw [Low.exponent,scale,log_exp,div_neg,neg_div]
  exact (show s/1 = s by simp) ▸ (Square.zoom_limit scale_pos
    (tendsto_nhdsWithin_iff.mp scale_limit).1 (f := fun r => μ.real (closedBall z r))
    (fun _ _ h => measureReal_mono (closedBall_subset_closedBall h))
    hp (fun _ => measureReal_le_one) hx hy zero_lt_one)

/-- A dimension formula from finite-sum entropy, with no separation condition. -/
theorem ergodic (hT : Ergodic T P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1) :
    ErgodicFormula P T d l := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  have hi := pointwise hT.1 hd hf hl hu
  have hc : ∀ᵐ x ∂P, pointRate P T d l x = entropyRate P T d l :=
    (observeCode hT.1.measurable hd hf hl).constant hT
  constructor
  · filter_upwards [hi,hc] with x hx he
    rw [← he]
    exact hx.1
  refine dimension_ae (measurable_project hT.1.measurable hd l) ?_
  filter_upwards [hi,hc] with x hx he
  rw [← he]
  exact hx.2

end
end Astra.Stationary
#print axioms Astra.Stationary.ergodic
