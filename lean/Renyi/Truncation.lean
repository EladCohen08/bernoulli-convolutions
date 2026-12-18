import Renyi.Density

/-! # Logarithmic moments and a moving cutoff -/

open MeasureTheory Real Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
noncomputable section

/-- At u = 0 this is just integrability of the q-th power. -/
def LogMoment (μ : Measure ℝ) (q u : ℝ) : Prop :=
  Integrable (fun x => log (max 1 (density μ x)) ^ u * density μ x ^ q)

lemma logMoment_zero {μ : Measure ℝ} {q : ℝ} (hq : 0 < q) (hf : HasDensityIn μ q) :
    LogMoment μ q 0 := by
  simpa only [LogMoment,Real.rpow_zero,one_mul] using density_power hq hf

lemma lower_int {μ : Measure ℝ} [IsProbabilityMeasure μ] {r q : ℝ}
    (hr : 1 < r) (hrq : r < q) (hf : HasDensityIn μ q) :
    Integrable (fun x => density μ x ^ r) := by
  have hi := density_power (by linarith : 0 < q) hf
  have hm := density_meas μ
  apply ((density_int μ).add hi).mono' (by fun_prop)
  filter_upwards with x
  have hn := density_nn μ x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _),Pi.add_apply]
  rcases le_total (density μ x) 1 with he | he
  · exact (Real.rpow_le_self_of_le_one hn he hr.le).trans
      (le_add_of_nonneg_right (rpow_nonneg hn _))
  · exact (Real.rpow_le_rpow_of_exponent_le he hrq.le).trans (le_add_of_nonneg_left hn)

def tail (μ : Measure ℝ) (q u δ : ℝ) (n : ℕ) (x : ℝ) :=
  if exp (δ*n) ≤ density μ x then (δ*n)^u * density μ x ^ q else 0

variable {μ : Measure ℝ} {q u δ : ℝ}

lemma tail_meas (μ : Measure ℝ) (q u δ : ℝ) (n : ℕ) : Measurable (tail μ q u δ n) := by
  have hm := density_meas μ
  exact Measurable.ite (measurableSet_le measurable_const hm) (by fun_prop) measurable_const

lemma tail_dom (hδ : 0 < δ) (hu : 0 ≤ u) (n : ℕ) (x : ℝ) :
    ‖tail μ q u δ n x‖ ≤ log (max 1 (density μ x)) ^ u * density μ x ^ q := by
  have hn := density_nn μ x
  have ha : 0 ≤ log (max 1 (density μ x)) := log_nonneg (le_max_left _ _)
  unfold tail
  split_ifs with he
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      ((Real.le_log_iff_exp_le (by positivity : 0 < max 1 (density μ x))).mpr
        (he.trans (le_max_right _ _))) hu) (by positivity)
  · rw [norm_zero]
    positivity

lemma tail_int (hδ : 0 < δ) (hu : 0 ≤ u) (hi : LogMoment μ q u) (n : ℕ) :
    Integrable (tail μ q u δ n) :=
  Integrable.mono' hi (tail_meas ..).aestronglyMeasurable
    (Eventually.of_forall (tail_dom hδ hu n))

theorem tail_vanish (hδ : 0 < δ) (hu : 0 ≤ u) (hi : LogMoment μ q u) :
    Tendsto (fun n => ∫ x, tail μ q u δ n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => exp (δ*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  have h : ∀ᵐ x ∂volume, Tendsto (fun n => tail μ q u δ n x) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) := by
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (density μ x))] with n hn
    simp [tail,hn.not_ge]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _
    (fun n => (tail_meas μ q u δ n).aestronglyMeasurable) hi
    (fun n => Eventually.of_forall (tail_dom hδ hu n)) h

end
end Astra.Renyi
#print axioms Astra.Renyi.tail_vanish
