import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Closing the last passage to absolute continuity in §5

The approximating kernels may be signed. Dominate the limit by the
sum of the absolute values of the individual bands as measures. This
argument only needs weak convergence on continuous tests in [0, 1].
-/

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology
namespace Astra

private theorem test_bound {U : Set ℝ} (hU : MeasurableSet U)
    {g f : ℝ → ℝ} (hg : Integrable g) (hf : Continuous f) (hs : EqOn f 0 Uᶜ)
    (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    ENNReal.ofReal (∫ x, f x * g x) ≤
      (volume.withDensity (fun x => ENNReal.ofReal |g x|)) U := by
  rw [withDensity_apply _ hU, ← ofReal_integral_eq_lintegral_ofReal
    hg.abs.integrableOn (Eventually.of_forall fun x => abs_nonneg (g x)),
    ← integral_indicator hU]
  have hfm : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1 :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  apply ENNReal.ofReal_le_ofReal
  refine integral_mono (hg.bdd_mul hf.aestronglyMeasurable hfm) (hg.abs.indicator hU) ?_
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (h1 x))
  · simp [hx, hs (show x ∈ Uᶜ from hx)]

/-- Summable L¹ costs of a series of signed bands imply absolute continuity
of its weak limit. No assumption that the limit has a density occurs here. -/
theorem ac_of_bands {μ : Measure ℝ} [IsFiniteMeasure μ] (g : ℕ → ℝ → ℝ)
    (hg : ∀ j, Integrable (g j)) (hc : Summable fun j => ∫ x, |g j x|)
    (hw : ∀ f : ℝ → ℝ, Continuous f → 0 ≤ f → f ≤ 1 →
      Tendsto (fun n => ∑ j ∈ range n, ∫ x, f x * g j x) atTop (𝓝 (∫ x, f x ∂μ))) :
    μ ≪ volume := by
  let ν : ℕ → Measure ℝ := fun j => volume.withDensity (fun x => ENNReal.ofReal |g j x|)
  have hν (j : ℕ) : ν j univ = ENNReal.ofReal (∫ x, |g j x|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hg j).abs
      (Eventually.of_forall fun x => abs_nonneg (g j x))]
    simp [ν, withDensity_apply]
  let ρ := Measure.sum ν
  have hρ : ρ ≪ volume := by
    intro s hs
    rw [show ρ = Measure.sum ν from rfl, Measure.sum_apply_of_countable]
    have hz (j : ℕ) : ν j s = 0 := withDensity_absolutelyContinuous volume _ hs
    simp [hz]
  have : IsFiniteMeasure ρ := by
    constructor
    rw [show ρ = Measure.sum ν from rfl, Measure.sum_apply_of_countable]
    simp_rw [hν]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => abs_nonneg _) hc]
    exact ENNReal.ofReal_lt_top
  have bound (U : Set ℝ) (hU : IsOpen U) : μ U ≤ ρ U := by
    rw [hU.measure_eq_biSup_integral_continuous μ]
    simp only [iSup_le_iff]
    intro f hf hs h0 h1
    apply le_of_tendsto (ENNReal.tendsto_ofReal (hw f hf h0 h1))
    filter_upwards with n
    rw [show ρ = Measure.sum ν from rfl, Measure.sum_apply_of_countable]
    refine le_trans ?_ (sum_le_tsum (range n))
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      exact ENNReal.ofReal_add_le.trans <| add_le_add ih
        (test_bound hU.measurableSet (hg n) hf hs h0 h1)
  intro s hs
  apply le_antisymm _ bot_le
  apply le_of_forall_gt
  intro r hr
  obtain ⟨U, hsU, hU, hu⟩ := s.exists_isOpen_lt_of_lt r ((hρ hs).trans_lt hr)
  exact (measure_mono hsU).trans_lt ((bound U hU).trans_lt hu)

end Astra
#print axioms Astra.ac_of_bands
