import Nonintegral

/-! # A purely arithmetic sufficient test for finite injectivity

Only algebraic units can have exact binary overlaps. This gives the
density criterion for all other algebraic contractions and, in particular,
for every contraction with a positive rational power. -/
open Real Finset MeasureTheory
namespace Astra.Density

private lemma reflected_sum {x : ℝ} (hx : x ≠ 0) (n : ℕ) (u : ℕ → Bool) :
    (∑ i ∈ range n, x⁻¹ ^ i * dig (u (n-1-i))) =
      (x⁻¹)^(n-1) * ∑ j ∈ range n, x ^ j * dig (u j) := by
  rw [← sum_range_reflect (fun j => x ^ j * dig (u j)) n, mul_sum]
  apply sum_congr rfl
  intro i hi
  have le : i ≤ n-1 := by have := mem_range.mp hi; omega
  rw [← mul_assoc]
  have e : x⁻¹^(n-1) * x^(n-1-i) = x⁻¹^i := by
    conv_lhs => lhs; rhs; rw [← Nat.add_sub_of_le le]
    rw [pow_add, mul_assoc, inv_pow x (n-1-i), inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]
  rw [e]

theorem noOverlap_of_inverse {x : ℝ} (hx : x ≠ 0) (h : NoOverlap x⁻¹) : NoOverlap x := by
  intro n u v diff he
  apply h n (fun i => u (n-1-i)) (fun i => v (n-1-i))
  · obtain ⟨i,hi,hne⟩ := diff
    refine ⟨n-1-i, by omega, ?_⟩
    rwa [show n-1-(n-1-i) = i by omega]
  · rw [reflected_sum hx, reflected_sum hx, he]

/-- Algebraic contractions outside the group of algebraic units. -/
theorem nonunit_density_iff {x : ℝ} (hl : 1/2 < x) (hu : x < 1)
    (ha : IsAlgebraic ℚ x) (hn : ¬(IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹))
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    bernoulliConv x p ≪ volume ↔ log (1/x) < binEntropy p := by
  by_cases hic : IsIntegral ℤ x
  · have pos : 0 < x := by linarith
    have lo := one_lt_inv₀ pos |>.mpr hu
    have hi : x⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ pos]; linarith
    have hd : NoOverlap (x⁻¹)⁻¹ := by
      rw [inv_inv]
      exact noOverlap_of_inverse pos.ne' (noOverlap_of_not_integral (fun h => hn ⟨hic,h⟩))
    simpa [one_div] using no_overlap_density_iff lo hi ha.inv hd hp hq
  · exact nonintegral_density_iff hl hu ha hic hp hq

/-- All positive integer roots of rationals in the overlap range. -/
theorem rational_power_density_iff {x : ℝ} (hl : 1/2 < x) (hu : x < 1)
    {n : ℕ} (hn : 0 < n) {q : ℚ} (he : x^n = q)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    bernoulliConv x p ≪ volume ↔ log (1/x) < binEntropy p := by
  have ha : IsAlgebraic ℚ x := by
    apply IsAlgebraic.of_pow hn
    rw [he]
    exact isAlgebraic_algebraMap (R:=ℚ) (A:=ℝ) q
  refine nonintegral_density_iff hl hu ha ?_ hp hq
  intro hint
  have hpow := hint.pow n
  rw [he,isIntegral_ratCast_iff] at hpow
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hpow
  change (z:ℚ) = q at hz
  have eq : (z:ℝ) = x^n := by rw [he,← hz]; simp
  have pos : 0 < x := by linarith
  have lo : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [eq]; positivity)
  have hi : z < 1 := by
    exact_mod_cast (show (z:ℝ) < 1 by rw [eq]; exact pow_lt_one₀ pos.le hu hn.ne')
  omega

end Astra.Density
#print axioms Astra.Density.noOverlap_of_inverse
#print axioms Astra.Density.nonunit_density_iff
#print axioms Astra.Density.rational_power_density_iff
