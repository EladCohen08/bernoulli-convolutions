import Renyi.CEvenOdd
import Renyi.SqDistinct

/-! # Continuous Bernoulli densities throughout a range of rational parameters -/
open MeasureTheory Real
namespace Astra.Regularity
open Density Renyi
noncomputable section
variable {p l : ℝ}

/-- Signed ratios. The no-overlap requirement concerns the squared ratio. -/
theorem binary_continuous (hu : l^2 < 1) (ha : IsAlgebraic ℚ (l^2))
    (hd : NoOverlap (l^2)) (hp : 0 < p) (hp' : p < 1)
    (hg : p^2+(1-p)^2 < l^2) :
    RapidFourier (bernoulliConv l p) ∧ RapidDensity (bernoulliConv l p) := by
  have hl : 1/2 < l^2 := by nlinarith [sq_nonneg (p-1/2)]
  have hl0 : 0 < l^2 := by linarith
  obtain ⟨h1,h2⟩ := nonexceptional hl hu hd
  rw [← Renyi.binary_law l hp hp']
  refine of_even_entropy _ (by intro e; rw [e] at hl; norm_num at hl) hu ha h1 h2 ?_
  rw [binary_h hd,log_inv]
  norm_num
  simpa only [Real.log_pow,Nat.cast_ofNat] using log_lt_log (by positivity) hg

lemma power_arithmetic (hl : 0 < l) (hu : l < 1)
    {n : ℕ} (hn : 0 < n) {r : ℚ} (he : l^n = r) :
    IsAlgebraic ℚ l ∧ NoOverlap l := by
  constructor
  · apply IsAlgebraic.of_pow hn
    rw [he]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r
  refine noOverlap_of_not_integral ?_
  intro hint
  have hpow := hint.pow n
  rw [he,isIntegral_ratCast_iff] at hpow
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hpow
  change (z:ℚ) = r at hz
  have eq : (z:ℝ) = l^n := by rw [he,← hz]; simp
  have lo : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [eq]; positivity)
  have hi : z < 1 := by
    exact_mod_cast (show (z:ℝ) < 1 by rw [eq]; exact pow_lt_one₀ hl.le hu hn.ne')
  omega

/-- Any real ratio with a nonzero rational power, including negative ratios. -/
theorem rational_power_continuous (hu : l^2 < 1)
    {n : ℕ} (hn : 0 < n) {r : ℚ} (he : l^n = r)
    (hp : 0 < p) (hp' : p < 1) (hg : p^2+(1-p)^2 < l^2) :
    RapidFourier (bernoulliConv l p) ∧ RapidDensity (bernoulliConv l p) := by
  have h2 : (l^2)^n = ((r^2:ℚ):ℝ) := by rw [← pow_mul,mul_comm, pow_mul,he,Rat.cast_pow]
  obtain ⟨ha,hd⟩ := power_arithmetic (lt_trans (by positivity) hg) hu hn h2
  exact binary_continuous hu ha hd hp hp' hg

theorem rational_continuous {r : ℚ} (hu : r^2 < 1) (hp : 0 < p) (hp' : p < 1)
    (hg : p^2+(1-p)^2 < (r:ℝ)^2) :
    RapidFourier (bernoulliConv r p) ∧ RapidDensity (bernoulliConv r p) :=
  rational_power_continuous (by exact_mod_cast hu) Nat.one_pos (r := r) (pow_one _) hp hp' hg

/-- In particular this holds for every rational in (1/√2,1). -/
theorem fair_rational {r : ℚ} (hl : 1/2 < r^2) (hu : r^2 < 1) :
    RapidFourier (bernoulliConv r (1/2)) ∧ RapidDensity (bernoulliConv r (1/2)) := by
  refine rational_continuous hu (by norm_num) (by norm_num) ?_
  have h : ((1/2:ℚ):ℝ) < ((r^2:ℚ):ℝ) := Rat.cast_lt.mpr hl
  push_cast at h
  linarith

theorem three_quarters :
    RapidDensity (bernoulliConv (3/4) (1/2)) ∧ RapidDensity (bernoulliConv (3/4) (1/3)) := by
  constructor
  · simpa using (fair_rational (r := 3/4) (by norm_num) (by norm_num)).2
  simpa using (rational_continuous (r := 3/4) (p := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end
end Astra.Regularity
#print axioms Astra.Regularity.binary_continuous
#print axioms Astra.Regularity.rational_power_continuous
#print axioms Astra.Regularity.fair_rational
#print axioms Astra.Regularity.three_quarters
