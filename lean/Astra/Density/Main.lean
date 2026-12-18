import Astra.Density.PowerAsymp

/-!
# Arithmetic inputs for the density theorem

* `Astra.Density.entropy_gt_of_ac` — the "only if" direction of the target, for all real
  `1/2 < λ < 1` (proved).
* `Astra.Density.rationalPowerLemma_holds` — the manuscript's Lemma 6 for `P < 2Q` (proved).
* `Astra.Density.fourierDecay_rat` — hypothesis (1) for every rational `1/2 < λ < 1` (proved).
* `Astra.Density.target_of_mainAnalytic` — the full target follows from the manuscript's
  Theorem 1 specialised to binary digits (`MainAnalyticBinary`), proved in `Astra.DensityResult`.
-/

open MeasureTheory

namespace Astra.Density

/-- Fourier decay (1) for every rational `1/2 < λ < 1` and `0 < p < 1`. -/
theorem fourierDecay_rat (lam : ℚ) (h0 : (1 / 2 : ℚ) < lam) (h1 : lam < 1) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) : FourierDecay (bernoulliConv (lam : ℝ) p) := by
  have hl0 : (0 : ℝ) < lam := lt_trans (by norm_num) (rat_half_lt h0)
  obtain ⟨P, Q, hcop, hQ2, hQP, hP2Q, hlamPQ⟩ := rat_num_den_facts lam h0 h1
  have hβ : 1 / (lam : ℝ) = (P : ℝ) / Q := by rw [hlamPQ, one_div_div]
  have hpow := rationalPowerLemma_holds P Q hcop hQ2 hQP hP2Q
  rw [← hβ] at hpow
  exact fourierDecay_of_power hl0 (rat_lt_one h1) hp0 hp1 (by positivity) hpow

/-- **The target, conditional only on the manuscript's Theorem 1 (binary digits).** -/
theorem target_of_mainAnalytic (hM : MainAnalyticBinary) : Target :=
  target_of_main_and_power hM rationalPowerLemma_holds

end Astra.Density
