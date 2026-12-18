import Renyi.Binary
import Many.Example

/-! # Explicit rational counterexamples to a uniform regularity improvement -/
open Real MeasureTheory Finset
open scoped Classical
namespace Astra.Renyi
open Many Density
noncomputable section

lemma pow_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b : ℕ) (hb : 0 < b) (he : y ^ b < x ^ a) : y < x ^ ((a:ℝ)/b) := by
  rw [← pow_lt_pow_iff_left₀ hy (Real.rpow_nonneg hx _) hb.ne',← rpow_mul_natCast hx,
    div_mul_cancel₀ _ (by positivity),rpow_natCast]
  exact he

lemma pow_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b : ℕ) (hb : 0 < b) (he : x ^ a < y ^ b) : x ^ ((a:ℝ)/b) < y := by
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg hx _) hy hb.ne',← rpow_mul_natCast hx,
    div_mul_cancel₀ _ (by positivity),rpow_natCast]
  exact he

set_option exponentiation.threshold 1100 in
lemma surplus_141 : log (3/2) < binEntropy (141/1000) := by
  have h := log_lt_log (by positivity : (0:ℝ) < (3/2)^1000)
    (by norm_num : (3/2:ℝ)^1000 < ((141/1000)⁻¹)^141 * ((859/1000)⁻¹)^859)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  rw [binEntropy,show (1:ℝ)-141/1000 = 859/1000 by norm_num]
  push_cast at h
  linarith only [h]

lemma deficit_141 :
    (2/3:ℝ)^((101/100:ℝ)-1) < (141/1000:ℝ)^(101/100:ℝ) + (1-141/1000:ℝ)^(101/100:ℝ) := by
  have h1 := pow_lower (by norm_num : (0:ℝ) ≤ 141/1000) (by norm_num : (0:ℝ) ≤ 138264696/10^9)
    101 100 (by decide) (by norm_num)
  have h2 := pow_lower (by norm_num : (0:ℝ) ≤ 859/1000) (by norm_num : (0:ℝ) ≤ 857695428/10^9)
    101 100 (by decide) (by norm_num)
  have h3 := pow_upper (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 995954/10^6)
    1 100 (by decide) (by norm_num)
  rw [show (1:ℝ)-141/1000 = 859/1000 by norm_num,show (101/100:ℝ)-1 = 1/100 by norm_num]
  push_cast at h1 h2 h3
  linarith only [h1,h2,h3]

theorem binary_141 : Rough (bernoulliConv (2/3) (141/1000)) (101/100) := by
  have hac : bernoulliConv (2/3) (141/1000) ≪ volume := by
    apply (rational_power_density_iff (by norm_num) (by norm_num) (n := 1) Nat.one_pos
      (q := 2/3) (by norm_num) (by norm_num) (by norm_num)).mpr
    rw [show (1:ℝ)/(2/3) = 3/2 by norm_num]
    exact surplus_141
  exact ⟨hac,fun h => deficit_141.not_ge
    (binary_test (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨hac,h⟩)⟩

lemma surplus_sixth : log (3/2) < (1-5/6) * -log (1-5/6) + (5/6) * -log (5/6) := by
  have h := log_lt_log (by norm_num : (0:ℝ) < (3/2)^6)
    (by norm_num : ((3:ℝ)/2)^6 < (1/6)⁻¹ * ((5/6)⁻¹)^5)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_inv,log_inv] at h
  rw [show (1:ℝ)-5/6=1/6 by norm_num]
  push_cast at h
  linarith only [h]

lemma deficit_sixth {p : ℝ} (hp : 0 < p) (hp' : p+5/6 < 1) :
    (2/3:ℝ)^((8/5:ℝ)-1) < p^(8/5:ℝ) + (1-p-5/6)^(8/5:ℝ) + (5/6:ℝ)^(8/5:ℝ) := by
  have h1 := pow_lower (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num : (0:ℝ) ≤ 18763333/10^9)
    8 5 (by decide) (by norm_num)
  have h2 := pow_lower (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (0:ℝ) ≤ 746981775/10^9)
    8 5 (by decide) (by norm_num)
  have h3 := pow_upper (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 78406/10^5)
    3 5 (by decide) (by norm_num)
  have hj := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 8/5)).2
    (show p ∈ Set.Ici (0:ℝ) from hp.le)
    (show 1-p-5/6 ∈ Set.Ici (0:ℝ) from show 0 ≤ 1-p-5/6 by linarith)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show 1/2*p+1/2*(1-p-5/6) = 1/12 by ring] at hj
  rw [show (8/5:ℝ)-1 = 3/5 by norm_num]
  push_cast at h1 h2 h3
  linarith only [h1,h2,h3,hj]

theorem overlapping_sixth {p : ℝ} (hp : 0 < p) (hp' : p+5/6 < 1) :
    Rough (law (Three.system hp (by norm_num : (0:ℝ) < 5/6) hp') (2/3)) (8/5) := by
  have hac := Three.ac hp (by norm_num) hp' surplus_sixth
  refine ⟨hac,fun h => (deficit_sixth hp hp').not_ge ?_⟩
  have ht := letter_test _ (by norm_num) (by norm_num) (by norm_num : (1:ℝ) < 8/5) ⟨hac,h⟩
  simpa [Three.system,Fin.sum_univ_succ,add_assoc] using ht

end
end Astra.Renyi
#print axioms Astra.Renyi.binary_141
#print axioms Astra.Renyi.overlapping_sixth
