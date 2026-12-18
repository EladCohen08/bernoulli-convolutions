import BinaryLaw

/-! # Removing the word test for nonintegral contractions

An exact overlap would yield a monic polynomial by looking at the
last differing digit. This gives a direct application in the monic
reciprocal case, for example when the reciprocal is √3. -/
open Polynomial Finset Real MeasureTheory
namespace Astra.Density

private lemma last_digit {x : ℝ} {n : ℕ} (u v : ℕ → Bool)
    (he : (∑ i ∈ range n, x^i * dig (u i)) + x^n = ∑ i ∈ range n, x^i * dig (v i)) :
    IsIntegral ℤ x := by
  let c := fun i : ℕ => (if u i then (1:ℤ) else 0) - (if v i then 1 else 0)
  let P : ℤ[X] := ∑ i ∈ range n, C (c i) * X ^ i
  have h : P.degree < n := (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff <| WithBot.bot_lt_coe n).2 fun i hi =>
      (degree_C_mul_X_pow_le _ _).trans_lt <| WithBot.coe_lt_coe.2 (mem_range.mp hi)
  refine ⟨X^n + P, monic_X_pow_add h, ?_⟩
  have hd (i : ℕ) : (c i : ℝ) * x^i = x^i * dig (u i) - x^i * dig (v i) := by
    simp [c,dig, mul_sub, mul_comm]
  change aeval x (X^n + P) = 0
  simp only [P, map_add, map_pow, aeval_X, map_sum, map_mul, map_intCast,
    eq_intCast, hd, sum_sub_distrib]
  linarith

theorem noOverlap_of_not_integral {x : ℝ} (hx : ¬IsIntegral ℤ x) : NoOverlap x := by
  intro n
  induction n with
  | zero => rintro u v ⟨i,hi,_⟩; omega
  | succ n ih =>
    intro u v diff he
    rw [sum_range_succ, sum_range_succ] at he
    by_cases e : u n = v n
    · rw [e] at he
      obtain ⟨i,hi,ne⟩ := diff
      have : i ≠ n := by rintro rfl; contradiction
      exact ih u v ⟨i,by omega,ne⟩ (add_right_cancel he)
    cases hu : u n <;> cases hv : v n <;> simp [hu,hv] at e
    · exact hx (last_digit v u (by simpa [dig,hu,hv] using he.symm))
    · exact hx (last_digit u v (by simpa [dig,hu,hv] using he))

theorem nonintegral_density_iff {x : ℝ} (hl : 1/2 < x) (hu : x < 1)
    (ha : IsAlgebraic ℚ x) (hx : ¬IsIntegral ℤ x) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    bernoulliConv x p ≪ volume ↔ log (1/x) < binEntropy p := by
  have pos : 0 < x := by linarith
  have lo := one_lt_inv₀ pos |>.mpr hu
  have hi : x⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ pos]; linarith
  have hd : NoOverlap (x⁻¹)⁻¹ := by rw [inv_inv]; exact noOverlap_of_not_integral hx
  simpa [one_div] using no_overlap_density_iff lo hi ha.inv hd hp hq

theorem sqrt_three_density_iff {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    bernoulliConv (1 / √3) p ≪ volume ↔ log (√3) < binEntropy p := by
  have h : (1 / √3)^2 = ((1/3:ℚ):ℝ) := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have ha : IsAlgebraic ℚ (1 / √3) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [h]
    exact isAlgebraic_algebraMap (R:=ℚ) (A:=ℝ) (1/3)
  have hx : ¬IsIntegral ℤ (1 / √3) := by
    intro hi
    have hi' := hi.pow 2
    rw [h,isIntegral_ratCast_iff] at hi'
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    have : (3:ℤ) * z = 1 := by
      change (z:ℚ) = 1/3 at hz
      exact_mod_cast (show (3:ℚ)*z = 1 by rw [hz]; norm_num)
    omega
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h1 : 1 < √3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have h2 : √3 < 2 := by nlinarith
  have hl := one_div_lt_one_div_of_lt (by linarith : 0 < √3) h2
  simpa only [one_div_one_div] using
    nonintegral_density_iff hl (by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1) ha hx hp hq

end Astra.Density
#print axioms Astra.Density.noOverlap_of_not_integral
#print axioms Astra.Density.nonintegral_density_iff
#print axioms Astra.Density.sqrt_three_density_iff
