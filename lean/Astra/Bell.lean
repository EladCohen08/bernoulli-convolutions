import Astra.CutoffTail

/-! # A positive averaging kernel for the maximal estimate

Use the unnormalized Cauchy kernel. Both the upper convolution estimate
and the comparison with the mass-one cutoff follow from the quadratic
denominator. No second Fourier cutoff is required at this step.
-/
open Real Filter MeasureTheory FourierTransform
namespace Astra.Information
noncomputable section

lemma bell_int : Integrable bell := by
  unfold bell
  simp only [one_div]
  exact integrable_inv_one_add_sq

lemma bell_mass : (∫ t, bell t) = π := by
  simp [bell,one_div]

lemma bell_cont : Continuous bell := by
  unfold bell
  exact continuous_const.div (show Continuous (fun x : ℝ => 1+x^2) by fun_prop)
    fun x => (show 0 < 1+x^2 by positivity).ne'

lemma bell_le (x : ℝ) : bell x ≤ 1 :=
  (div_le_one (by positivity : 0 < 1+x^2)).mpr (by nlinarith)

lemma bell_product (x y d : ℝ) :
    bell y * bell (x-d*y) ≤ 2 * bell x * (bell y + d^2 * bell (x-d*y)) := by
  unfold bell
  field_simp
  nlinarith [sq_nonneg (x - 2*d*y),sq_nonneg d]

lemma bell_affine {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Integrable (fun y => bell (x-d*y)) :=
  (bell_int.comp_sub_left x).comp_mul_left' hd.ne'

lemma bell_bound {A d : ℝ} (hd : 0 < d) (hd' : d ≤ A) (x : ℝ) :
    (∫ y, bell y * bell (x-d*y)) ≤ (2 * π * (1 + A)) * bell x := by
  have hi : Integrable (fun y => bell y * bell (x-d*y)) := by
    refine bell_int.mul_bdd (c := 1) (g := fun y => bell (x-d*y))
      (bell_cont.comp (show Continuous (fun y => x-d*y) by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (bell_pos _)]
    exact bell_le _
  have hh := integral_mono hi ((bell_int.add ((bell_affine hd x).const_mul (d^2))).const_mul
    (2*bell x)) (fun y => bell_product x y d)
  have he : (∫ y, bell (x-d*y)) = d⁻¹ * π := by
    rw [Measure.integral_comp_mul_left (fun y => bell (x-y)) d, abs_of_pos (by positivity),
      integral_sub_left_eq_self, bell_mass,smul_eq_mul]
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add bell_int ((bell_affine hd x).const_mul (d^2)),
    integral_const_mul,he,bell_mass] at hh
  refine hh.trans ?_
  rw [show d^2 * (d⁻¹ * π) = d*π by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hd' (mul_pos pi_pos (bell_pos x)).le]

lemma relative_bell (x y : ℝ) :
    |bell (x-y) - bell x| ≤ (|y| + y^2) * bell x := by
  unfold bell
  rw [abs_le]
  have he : |2*(x-y)*y| ≤ (1+(x-y)^2)*|y| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y-1),sq_nonneg (x-y+1)]
  rw [abs_le] at he
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((x-y)*y),sq_nonneg y]

def phiCost (y : ℝ) := (|y| + y^2) * |phi y|

lemma phiCost_int : Integrable phiCost := by
  have hi (k : ℕ) := (𝓕⁻ cutoff).integrable_pow_mul volume k
  have h := (hi 1).add (hi 2)
  simp only [← phi_real,Complex.norm_real,Real.norm_eq_abs,pow_one,sq_abs] at h
  unfold phiCost
  simp only [add_mul]
  exact h

end
end Astra.Information
