import Astra.Smoothing
import Astra.Density.Main

/-! # The analytic estimate used in the transfer

Only a single cutoff and a single summable power are needed. The bound
is expressed in terms of the original random sum at successive scales.
-/

open Filter MeasureTheory Real
namespace Astra

def BandDecay (μ : Measure ℝ) : Prop :=
  ∃ k : ℝ → ℝ, Continuous k ∧ Integrable k ∧ (∫ x, k x) = 1 ∧
    ∃ C : ℝ, ∀ n : ℕ,
      (∫ x, |smooth μ k ((1/2) ^ (n+1)) x - smooth μ k ((1/2) ^ n) x|) ≤
        C * (1 / ((n+1 : ℕ) : ℝ) ^ 2)

theorem ac_of_band_decay {μ : Measure ℝ} [IsFiniteMeasure μ] (h : BandDecay μ) :
    μ ≪ volume := by
  obtain ⟨k, hk, hi, hm, C, hC⟩ := h
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
  apply ac_of_smooth hk hi hm (r := fun n => (1/2) ^ n) (fun _ => by positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hC
    (((summable_nat_add_iff 1).mpr hs).mul_left C)

/-- The binary estimate from §§2–5, proved in Astra.DensityResult. -/
def BandEstimate : Prop :=
  ∀ lam p : ℝ, 0 < lam → lam < 1 → 0 < p → p < 1 → Density.ExpSeparated lam →
    Real.log (1 / lam) < Real.binEntropy p →
    Density.FourierDecay (Density.bernoulliConv lam p) →
    BandDecay (Density.bernoulliConv lam p)

theorem density_of_band_estimate (h : BandEstimate) : Density.Target := by
  apply Density.target_of_mainAnalytic
  intro lam p hl0 hl1 hp0 hp1 he hs hf
  exact ac_of_band_decay (h lam p hl0 hl1 hp0 hp1 he hs hf)

end Astra
#print axioms Astra.ac_of_band_decay
#print axioms Astra.density_of_band_estimate
