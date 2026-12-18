import Renyi.Moments
import Renyi.Stopping

/-! # Integrability from averaged relative ball masses

Fatou is applied under the random law itself. Differentiating Lebesgue
measure with respect to that law detects any singular part and handles
absolute continuity and integrability in the same step.
-/
open MeasureTheory Metric Filter Topology
open scoped Classical ENNReal
namespace Astra.Square
open Renyi (density HasDensityIn)
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q K : ℝ}

def ratio (μ : Measure ℝ) (r x : ℝ) := μ.real (closedBall x r) / (2*r)

lemma ball_meas (μ : Measure ℝ) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ (closedBall x r)) := by
  let s := {p : ℝ × ℝ | dist p.2 p.1 ≤ r}
  have hs : MeasurableSet s :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  exact measurable_measure_prodMk_left (ν := μ) hs

lemma ratio_meas (μ : Measure ℝ) [SFinite μ] (r : ℝ) : Measurable (ratio μ r) :=
  (ball_meas μ r).ennreal_toReal.div_const _

lemma ratio_nn (μ : Measure ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ ratio μ r x :=
  div_nonneg measureReal_nonneg (by positivity)

lemma ratio_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (x : ℝ) : ratio μ r x ≤ 1/(2*r) :=
  div_le_div_of_nonneg_right measureReal_le_one (by positivity)

lemma ratio_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hq : 1 < q) : Integrable (fun x => ratio μ r x ^ (q-1)) μ := by
  apply Integrable.of_bound ((ratio_meas μ r).pow_const _).aestronglyMeasurable ((1/(2*r))^(q-1))
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ratio_nn μ hr x) _)]
    exact Real.rpow_le_rpow (ratio_nn μ hr _) (ratio_cap μ hr _) (sub_nonneg.mpr hq.le)

lemma ratio_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal (ratio μ (r n) x)) atTop
      (𝓝 ((volume.rnDeriv μ x)⁻¹)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ] with x hx
  refine (tendsto_inv_iff.mpr (hx.comp ht)).congr' ?_
  filter_upwards with n
  have hv : 0 < 2 * r n := mul_pos (by norm_num) (hp n)
  change (volume (closedBall x (r n)) / μ (closedBall x (r n)))⁻¹ = _
  rw [Real.volume_closedBall,ENNReal.inv_div (.inr ENNReal.ofReal_ne_top)
    (.inr (ENNReal.ofReal_pos.mpr hv).ne'),ratio,ENNReal.ofReal_div_of_pos hv,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma density_from_inverse (hq : 1 < q)
    (hi : (∫⁻ x, ((volume.rnDeriv μ x)⁻¹)^(q-1) ∂μ) ≠ ∞) :
    HasDensityIn μ q := by
  have hm : Measurable (fun x => ((volume.rnDeriv μ x)⁻¹)^(q-1)) :=
    (volume.measurable_rnDeriv μ).inv.pow_const _
  have hn := ae_lt_top hm hi
  have he : ∀ᵐ x ∂μ, volume.rnDeriv μ x ≠ 0 := by
    filter_upwards [hn] with x hx
    intro h
    exact hx.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨by rw [h,ENNReal.inv_zero],sub_pos.mpr hq⟩))
  have ha : μ ≪ volume :=
    (withDensity_absolutelyContinuous' (volume.measurable_rnDeriv μ).aemeasurable he).trans
      (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _))
  rw [Renyi.moments_iff ha (zero_lt_one.trans hq)]
  refine ((integrable_toReal_iff hm.aemeasurable (hn.mono fun _ h => h.ne)).mpr hi).congr ?_
  filter_upwards [Measure.inv_rnDeriv' ha] with x hx
  rw [← ENNReal.toReal_rpow]
  change (volume.rnDeriv μ x)⁻¹ = _ at hx
  rw [hx]; rfl

theorem density_of_ball_bound (hq : 1 < q) {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0))
    (hb : ∀ n, (∫ x, ratio μ (r n) x ^ (q-1) ∂μ) ≤ K) :
    HasDensityIn μ q := by
  let f := fun n x => ENNReal.ofReal (ratio μ (r n) x) ^ (q-1)
  have hm (n : ℕ) : Measurable (f n) :=
    (ratio_meas μ (r n)).ennreal_ofReal.pow_const _
  apply density_from_inverse hq
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal K)
  have hl : (fun x => ((volume.rnDeriv μ x)⁻¹)^(q-1)) =ᵐ[μ]
      fun x => liminf (fun n => f n x) atTop := by
    filter_upwards [ratio_limit μ hp ht] with x hx
    exact ((ENNReal.continuous_rpow_const.tendsto _).comp hx).liminf_eq.symm
  rw [lintegral_congr_ae hl]
  refine (lintegral_liminf_le hm).trans ?_
  have he (n : ℕ) : (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal K := by
    have hd := ofReal_integral_eq_lintegral_ofReal (ratio_integrable μ (hp n) hq)
      (ae_of_all _ fun x => Real.rpow_nonneg (ratio_nn μ (hp n) x) _)
    refine le_trans (le_of_eq ?_) (hd.symm.trans_le (ENNReal.ofReal_le_ofReal (hb n)))
    exact lintegral_congr (fun x => (ENNReal.ofReal_rpow_of_nonneg
      (ratio_nn μ (hp n) x) (sub_nonneg.mpr hq.le)))
  exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall he))

end
end Astra.Square
