import Astra.Classification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Absolute cosine products

Frequencies are measured so that a sign at scale one contributes cos(πt).
This file works directly with the product, without assuming its convergence.
-/

open Real Filter Finset
open scoped Topology
namespace Astra
noncomputable section

def factor (x : ℝ) := |cos (x * π)|

def amplitude (a t : ℝ) : ℝ := ∏' j : ℕ, factor (t / a ^ j)

theorem factor_error (x : ℝ) (k : ℤ) :
    1 - factor x ≤ |x - (k : ℝ)| * π := by
  have e : |cos ((k : ℝ) * π)| = 1 := by rw [cos_int_mul_pi, abs_zpow]; simp
  calc
    _ = |cos ((k : ℝ) * π)| - |cos (x * π)| := by rw [e]; rfl
    _ ≤ |cos ((k : ℝ) * π) - cos (x * π)| := abs_sub_abs_le_abs_sub _ _
    _ ≤ |(k : ℝ) * π - x * π| := abs_cos_sub_cos_le _ _
    _ = _ := by rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_pos pi_pos]

theorem factor_log {x : ℕ → ℝ} {m : ℕ → ℤ}
    (h : Summable fun j => |x j - (m j : ℝ)|) :
    Summable fun j => log (factor (x j)) := by
  have hs : Summable (fun j => 1 - factor (x j)) :=
    .of_nonneg_of_le (fun _ => sub_nonneg.mpr (abs_cos_le_one _))
      (fun j => factor_error _ (m j)) (h.mul_right π)
  simpa using Real.summable_log_one_add_of_summable hs.neg

theorem inv_approx {a : ℝ} (ha : 1 < a) (t : ℝ) :
    Summable fun j : ℕ => |t / a ^ j - ((0 : ℤ) : ℝ)| := by
  have ha0 : 0 < a := by linarith
  have hs := (summable_geometric_of_lt_one (inv_pos.mpr ha0).le
    (inv_lt_one_of_one_lt₀ ha)).mul_left |t|
  simpa [abs_div, abs_pow, abs_of_pos ha0, div_eq_mul_inv] using hs

theorem amplitude_product {a : ℝ} (ha : 1 < a) (t : ℝ) :
    HasProd (fun j : ℕ => factor (t / a ^ j)) (amplitude a t) := by
  have hs : Summable (fun j : ℕ => 1 - factor (t / a ^ j)) :=
    .of_nonneg_of_le (fun _ => sub_nonneg.mpr (abs_cos_le_one _))
      (fun _ => factor_error _ 0) ((inv_approx ha t).mul_right π)
  have h : Multipliable fun j : ℕ => factor (t / a ^ j) := by
    simpa using Real.multipliable_one_add_of_summable hs.neg
  exact h.hasProd

theorem amplitude_step {a : ℝ} (ha : 1 < a) (t : ℝ) :
    amplitude a (t * a) = factor (t * a) * amplitude a t := by
  have h : HasProd (fun j : ℕ => factor (t * a / a ^ (j + 1))) (amplitude a t) := by
    simpa only [pow_succ, mul_div_mul_right _ _ (show a ≠ 0 by linarith)]
      using amplitude_product ha t
  simpa [amplitude] using (HasProd.zero_mul (f := fun j => factor (t * a / a ^ j)) h).tprod_eq

theorem amplitude_tail {a : ℝ} (ha : 1 < a) (n : ℕ) :
    amplitude a (a ^ n) = (∏ j ∈ range n, factor (a ^ (j + 1))) * amplitude a 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, amplitude_step ha, ih, prod_range_succ, pow_succ]
    ring

end
end Astra
#print axioms Astra.amplitude_product
#print axioms Astra.amplitude_tail
