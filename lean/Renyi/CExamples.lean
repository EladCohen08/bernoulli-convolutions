import Renyi.CHigher
import Renyi.CBinary

/-! # Explicit higher integrability for biased binary sums -/
open Real MeasureTheory
namespace Astra.Regularity
open Density Renyi
noncomputable section
variable {p q l : ℝ}

theorem binary_higher (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (hq : 2 ≤ q)
    (hg : (p^2+(1-p)^2)^q < l^(2*(q-1))) :
    HasDensityIn (bernoulliConv l p) q := by
  have hl0 : 0 < l := by linarith
  obtain ⟨h1,h2⟩ := nonexceptional hl hu hd
  have hh := higher_of_entropy (binary hp hp') ((one_lt_inv₀ hl0).mpr hu) ha.inv h1 h2 hq
  rw [inv_inv,Renyi.binary_law,binary_h hd hp hp',log_inv] at hh
  have he := log_lt_log (by positivity) hg
  rw [log_rpow (by positivity),log_rpow hl0] at he
  norm_num at hh
  apply hh
  linarith only [he]

theorem rational_power_higher (hl : 1/2 < l) (hu : l < 1) {n : ℕ} (hn : 0 < n)
    {r : ℚ} (he : l^n = r) (hp : 0 < p) (hp' : p < 1) (hq : 2 ≤ q)
    (hg : (p^2+(1-p)^2)^q < l^(2*(q-1))) :
    HasDensityIn (bernoulliConv l p) q := by
  obtain ⟨ha,hd⟩ := power_arithmetic (by linarith) hu hn he
  exact binary_higher hl hu ha hd hp hp' hq hg

/-- In the fair case, λ^(2(q−1)) > 2^(−q) is a sufficient test. -/
theorem fair_power_higher (hl : 1/2 < l) (hu : l < 1) {n : ℕ} (hn : 0 < n)
    {r : ℚ} (he : l^n = r) (hq : 2 ≤ q)
    (hg : (1/2:ℝ)^q < l^(2*(q-1))) :
    HasDensityIn (bernoulliConv l (1/2)) q := by
  refine rational_power_higher hl hu hn he (by norm_num) (by norm_num) hq ?_
  rwa [show (1/2:ℝ)^2+(1-1/2)^2 = 1/2 by norm_num]

theorem fair_two_thirds (hq : 2 ≤ q)
    (hg : q < 2*log (3/2) / (2*log (3/2) - log 2)) :
    HasDensityIn (bernoulliConv (2/3) (1/2)) q := by
  refine fair_power_higher (by norm_num) (by norm_num) Nat.one_pos (r := 2/3) (by norm_num) hq ?_
  have hp : log 2 < 2*log (3/2) := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ)<(3/2)^2)
  rw [lt_div_iff₀ (sub_pos.mpr hp)] at hg
  rw [← log_lt_log_iff (by positivity) (by positivity),log_rpow (by norm_num),
    log_rpow (by norm_num),one_div,log_inv,show (2:ℝ)/3 = (3/2)⁻¹ by norm_num,log_inv]
  linarith

theorem sixth_two_thirds : HasDensityIn (bernoulliConv (2/3) (1/2)) 6 := by
  refine fair_power_higher (by norm_num) (by norm_num) Nat.one_pos (r := 2/3)
    (by norm_num) (by norm_num) ?_
  rw [show (2:ℝ)*(6-1) = 10 by norm_num]
  norm_num

theorem third_three_fifths : HasDensityIn (bernoulliConv (3/5) (1/2)) 3 := by
  refine fair_power_higher (by norm_num) (by norm_num) Nat.one_pos (r := 3/5)
    (by norm_num) (by norm_num) ?_
  rw [show (2:ℝ)*(3-1) = 4 by norm_num]
  norm_num

end
end Astra.Regularity
#print axioms Astra.Regularity.binary_higher
#print axioms Astra.Regularity.fair_two_thirds
#print axioms Astra.Regularity.sixth_two_thirds
#print axioms Astra.Regularity.third_three_fifths
