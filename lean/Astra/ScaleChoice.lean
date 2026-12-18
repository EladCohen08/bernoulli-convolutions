import Astra.PrefixTail

/-! # Choosing a prefix for each dyadic band

Choose the number L of intervening scales first, then fit the prefix
length n to the coarse endpoint. For λ > 1/2 we have n ≥ j eventually.
The proof only uses this lower bound on n.
-/
open Real Filter MeasureTheory
namespace Astra.Analysis
open Astra.Information
noncomputable section

def rad (j : ℕ) : ℝ := (1/2 : ℝ)^j
lemma rad_pos (j : ℕ) : 0 < rad j := by unfold rad; positivity

lemma power_gap {d e : ℝ} (h : d < e) (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, K * (j:ℝ)^d ≤ (j:ℝ)^e := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop K] with j hj hj'
  have hj0 : (0:ℝ) < j := by positivity
  exact (mul_le_mul_of_nonneg_right hj' (rpow_pos_of_pos hj0 d).le).trans_eq
    (by simp only [Function.comp_apply,← rpow_add hj0, sub_add_cancel])

lemma fit_power {lam S : ℝ} (hl : 1/2 < lam) (hu : lam < 1)
    (hs : 0 < S) {j : ℕ} (hj : S ≤ lam^j) :
    ∃ n ≥ j, S ≤ lam^n ∧ lam^n ≤ 2*S := by
  have hl0 : 0 < lam := by linarith
  have hs1 := hj.trans (pow_le_one₀ hl0.le hu.le)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near
    (show 1 ≤ S⁻¹ by exact (one_le_inv₀ hs).mpr hs1) ((one_lt_inv₀ hl0).mpr hu)
  rw [inv_pow, inv_le_inv₀ (by positivity) hs] at h₁
  rw [inv_pow,inv_lt_inv₀ hs (by positivity),pow_succ] at h₂
  have hn : j ≤ n := by
    by_contra! hx
    have hle := (pow_le_pow_iff_right_of_lt_one₀ hl0 hu).mpr (show n+1 ≤ j from hx)
    rw [pow_succ] at hle
    exact (h₂.trans_le hj).not_ge hle
  exact ⟨n,hn,h₁,by nlinarith [pow_pos hl0 n]⟩

lemma lower_scale {lam : ℝ} {n j L : ℕ}
    (hj : j ≤ n) (hL : ((L:ℝ)+1)*log 2 ≤ √(j:ℝ))
    (hn : lam^n ≤ 2 * scale (rad j) L) :
    lam^n * exp (-√(n:ℝ)) ≤ rad j := by
  have he : (2:ℝ)^(L+1) ≤ exp (√(n:ℝ)) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,Nat.cast_add,Nat.cast_one]
    exact hL.trans (sqrt_le_sqrt (by exact_mod_cast hj))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine hn.trans ?_
  rw [scale,← mul_assoc,← pow_succ',mul_comm]
  exact mul_le_mul_of_nonneg_left he (rad_pos _).le

theorem choose_scales {lam δ : ℝ} (hl : 1/2 < lam) (hu : lam < 1) (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∃ n L : ℕ, j ≤ n ∧ (L:ℝ) ≤ (n:ℝ)^δ ∧
      L ≤ n ∧ (j:ℝ)^d ≤ 2 * L ∧
      lam^n * exp (-√(n:ℝ)) ≤ rad j ∧ scale (rad j) L ≤ lam^n ∧
      lam^n ≤ 2 * scale (rad j) L := by
  let d := min δ (1/4)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hd1 : d < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht2 := log_pos (show (1:ℝ)<2 by norm_num)
  have hlam := log_pos (show 1 < 2*lam by linarith)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 2,
    power_gap hd1 (2 * log 2),power_gap (show d < 1 by linarith) (log 2 / log (2*lam))]
    with j hj hj2 hj3 hj4
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  change 2 ≤ (j:ℝ)^d at hj2
  rw [rpow_one] at hj4
  let L := ⌊(j:ℝ)^d⌋₊
  have hL : (L:ℝ) ≤ (j:ℝ)^d := Nat.floor_le (by positivity)
  have hL' : (j:ℝ)^d ≤ 2*L := by unfold L; linarith [Nat.lt_floor_add_one ((j:ℝ)^d)]
  have hs : scale (rad j) L ≤ lam^j := by
    have he : (2:ℝ)^L ≤ (2*lam)^j := by
      rw [← log_le_log_iff (by positivity) (pow_pos (by linarith) _),log_pow,log_pow]
      rw [div_mul_eq_mul_div,div_le_iff₀ hlam] at hj4
      linarith only [hj4,mul_le_mul_of_nonneg_right hL ht2.le]
    refine (mul_le_mul_of_nonneg_right he (rad_pos j).le).trans_eq ?_
    rw [rad,← mul_pow,show 2*lam*(1/2) = lam by ring]
  obtain ⟨n,hn,hs',hn'⟩ := fit_power hl hu (scale_pos (rad_pos j) _) hs
  have hLj : L ≤ j := by
    have he := hL.trans (rpow_le_rpow_of_exponent_le hj1 (show d ≤ 1 by linarith))
    rw [rpow_one] at he
    exact_mod_cast he
  have hLn := hL.trans ((rpow_le_rpow_of_exponent_le hj1 (min_le_left δ (1/4))).trans
    (rpow_le_rpow (Nat.cast_nonneg _) (show (j:ℝ) ≤ n by exact_mod_cast hn) hδ.le))
  refine ⟨n,L,hn,hLn,hLj.trans hn,hL',lower_scale hn ?_ hn',hs',hn'⟩
  rw [sqrt_eq_rpow]
  linarith only [hj3,mul_le_mul_of_nonneg_right (show (L:ℝ)+1 ≤ 2*(j:ℝ)^d by linarith) ht2.le]

end
end Astra.Analysis
#print axioms Astra.Analysis.choose_scales
