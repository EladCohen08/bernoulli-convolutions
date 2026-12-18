import Renyi.GFine

/-! # Synchronizing the two geometric scales for arbitrary contractions -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Filter
noncomputable section

open Analysis Information

lemma fit_levels {a x : ℝ} {j : ℕ} (ha : 0 < a) (hx : 2 ≤ x)
    (hx' : a ≤ x) (hj : 4*x ≤ j) :
    ∃ n L : ℕ, (1/(2*a))*j ≤ n ∧ x ≤ 2*L ∧ (L:ℝ) ≤ 2*x ∧
      (L:ℝ) ≤ j-a*n ∧ (j:ℝ)-a*n ≤ L+1 := by
  let n := ⌊((j:ℝ)-x)/a⌋₊
  have h1 : (n:ℝ) ≤ ((j:ℝ)-x)/a := Nat.floor_le (by apply div_nonneg _ ha.le;linarith)
  have h2 : ((j:ℝ)-x)/a < n+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ ha] at h1
  rw [div_lt_iff₀ ha] at h2
  let L := ⌊(j:ℝ)-a*n⌋₊
  have h3 : (L:ℝ) ≤ (j:ℝ)-a*n := Nat.floor_le (by linarith)
  have h4 : (j:ℝ)-a*n < L+1 := Nat.lt_floor_add_one _
  refine ⟨n,L,?_,by linarith,by linarith,h3,h4.le⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

lemma dyadic_bracket {l : ℝ} (hl : 0 < l) (j n L : ℕ)
    (h1 : (L:ℝ) ≤ j-(-log l/log 2)*n) (h2 : (j:ℝ)-(-log l/log 2)*n ≤ L+1) :
    scale (rad j) L ≤ l^n ∧ l^n ≤ 2*scale (rad j) L := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have he : log (scale (rad j) L) = L*log 2-j*log 2 := by
    rw [scale,log_mul (by positivity) (rad_pos _).ne',rad,log_pow,log_pow,
      one_div,log_inv];ring
  have hs : 0 < scale (rad j) L := scale_pos (rad_pos _) _
  rw [← log_le_log_iff hs (pow_pos hl n),← log_le_log_iff (pow_pos hl n) (by positivity),
    log_mul (by norm_num) hs.ne',he,log_pow]
  rw [div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hp] at h1
  rw [div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ hp] at h2
  constructor <;> linarith

lemma log_range {l : ℝ} {j n L : ℕ} (hL : ((L:ℝ)+1)*log 2 ≤ √(n:ℝ))
    (hn : l^n ≤ 2*scale (rad j) L) :
    l^n * exp (-√(n:ℝ)) ≤ rad j := by
  have he : (2:ℝ)^(L+1) ≤ exp (√(n:ℝ)) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,Nat.cast_add,Nat.cast_one]
    exact hL
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine hn.trans ?_
  rw [scale,← mul_assoc,← pow_succ',mul_comm]
  exact mul_le_mul_of_nonneg_left he (rad_pos _).le

end
end Astra.Resolution
