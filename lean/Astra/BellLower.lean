import Astra.Bell

/-! # Positive domination from a signed approximate identity -/
open Real MeasureTheory Filter
namespace Astra.Information
noncomputable section

private lemma relative_scaled {A : ℝ} (hA : 1 ≤ A) (x y : ℝ) :
    |bell (x-y/A) - bell x| * |phi y| ≤ (bell x / A) * phiCost y := by
  have ha : 0 < A := by linarith
  have he : |y/A| + (y/A)^2 ≤ (|y| + y^2)/A := by
    rw [abs_div,abs_of_pos ha, div_pow,add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg y) ha (by nlinarith))
  refine le_trans (mul_le_mul_of_nonneg_right ((relative_bell x (y/A)).trans
    (mul_le_mul_of_nonneg_right he (bell_pos x).le)) (abs_nonneg _)) ?_
  unfold phiCost
  exact le_of_eq (by ring)

private lemma signed_lower {A : ℝ} (hA : 1 ≤ A)
    (hcost : 2 * (∫ y, phiCost y) ≤ A) (x : ℝ) :
    bell x ≤ 2 * (∫ y, bell (x-y/A) * phi y) := by
  have ha : 0 < A := by linarith
  have hi : Integrable (fun y => bell (x-y/A) * phi y) := by
    refine phi_int.bdd_mul (c := 1) (f := fun y => bell (x-y/A))
      (bell_cont.comp (show Continuous (fun y => x-y/A) by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_pos (bell_pos _)]
    exact bell_le _
  have he : |∫ y, (bell (x-y/A) * phi y - bell x * phi y)| ≤
      ∫ y, bell x / A * phiCost y := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (phiCost_int.const_mul _) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,← sub_mul, abs_mul]
    exact relative_scaled hA x y
  rw [integral_sub hi (phi_int.const_mul _),integral_const_mul,phi_mass,mul_one,
    integral_const_mul,abs_le] at he
  have h : bell x / A * (∫ y, phiCost y) ≤ bell x / 2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ha (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hcost (bell_pos x).le]
  linarith

theorem bell_lower : ∃ A : ℝ, 1 ≤ A ∧
    ∀ x, bell x ≤ 2 * A^3 * (∫ y, bell y * phi (x-A*y)) := by
  let A := max 1 (2 * (∫ y, phiCost y))
  have ha : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  refine ⟨A,ha,fun x => ?_⟩
  have hl := signed_lower ha (le_max_right _ _) (x/A)
  let g := fun y => bell (x/A-y/A) * phi y
  have he : (∫ y, bell y * phi (x-A*y)) = A⁻¹ * ∫ y, g y := by
    have he' (y) : bell y * phi (x-A*y) = g (x-A*y) := by
      unfold g
      rw [show x/A - (x-A*y)/A = y by field_simp; ring]
    simp_rw [he']
    rw [Measure.integral_comp_mul_left (fun t => g (x-t)) A,
      integral_sub_left_eq_self,smul_eq_mul,abs_of_pos (by positivity)]
  rw [he,show 2*A^3 * (A⁻¹ * ∫ y, g y) = A^2 * (2 * ∫ y, g y) by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg A))
  unfold bell
  have hden : 0 < 1 + (x/A)^2 := by positivity
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hden]
  have hsq : (x/A)^2 ≤ x^2 := by
    rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ ha)
  nlinarith [one_le_pow₀ ha (n := 2), mul_nonneg (sq_nonneg x)
    (sub_nonneg.mpr (one_le_pow₀ ha (n := 2)))]

end
end Astra.Information
#print axioms Astra.Information.bell_lower
