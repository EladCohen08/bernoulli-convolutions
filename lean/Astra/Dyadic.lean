import Astra.Product
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The exceptional dyadic case
A telescoping identity works even at the zeros of the product.
-/

open Filter Finset Real
open scoped Topology
namespace Astra

private theorem sinc_double (x : ℝ) : sinc (2 * x) = sinc x * cos x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sinc_of_ne_zero (by positivity), sin_two_mul, sinc_of_ne_zero hx]
  field_simp

private theorem telescope (t : ℝ) (n : ℕ) :
    (∏ j ∈ range n, factor (t / 2 ^ j)) * |sinc (2 * (t / 2 ^ n * π))| =
      |sinc (2 * (t * π))| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc, show 2 * (t / 2 ^ (n+1) * π) =
      t / 2 ^ n * π by rw [pow_succ]; field_simp]
    unfold factor
    rw [mul_comm |cos _|, ← abs_mul, ← sinc_double]
    exact ih

theorem dyadic_formula (t : ℝ) : amplitude 2 t = |sinc (2 * (t * π))| := by
  have h := (amplitude_product (by norm_num : (1 : ℝ) < 2) t).tendsto_prod_nat
  have h0 : Tendsto (fun j : ℕ => 2 * (t / 2 ^ j * π)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    simpa using (((tendsto_const_nhds (x := t)).div_atTop hpow).mul_const π).const_mul 2
  have hs := h.mul (continuous_sinc.continuousAt.tendsto.comp h0).abs
  simp only [Function.comp_apply, sinc_zero, abs_one, mul_one, telescope] at hs
  exact tendsto_nhds_unique hs tendsto_const_nhds

theorem rapid_dyadic : RapidLog (amplitude 2) := by
  intro A _
  have ho := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 by norm_num)).bound one_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp ho
  refine ⟨max R 2, fun t ht => ?_⟩
  have h2 : 2 ≤ |t| := (le_max_right R _).trans ht
  have hpos : 0 < |t| := by linarith
  have hn := abs_pos.mp hpos
  have hl : 0 < log |t| := Real.log_pos (by linarith)
  have hu := hR |t| ((le_max_left _ _).trans ht)
  rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hpos.le] at hu
  rw [dyadic_formula, sinc_of_ne_zero (by positivity), abs_div, Real.rpow_neg hl.le]
  refine (div_le_div_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans ?_
  rw [one_div, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply inv_anti₀ (by positivity)
  exact hu.trans (by nlinarith [pi_gt_three])
end Astra
#print axioms Astra.dyadic_formula
#print axioms Astra.rapid_dyadic
