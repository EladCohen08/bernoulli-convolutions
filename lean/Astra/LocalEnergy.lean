import Astra.FilterTail
import Astra.Atomic

/-! # Localizing a square-integral estimate in physical space

Use a Cauchy weight at the larger radius V S to cover the central
region. Outside that region the original weight itself gains V⁻².
This avoids an explicit partition into intervals.
-/
open MeasureTheory Real
namespace Astra.Analysis
open Astra.Information
noncomputable section

def profile (S t x : ℝ) := S⁻¹ * bell ((x-t)/S)

lemma profile_pos {S : ℝ} (hs : 0 < S) (t x) : 0 ≤ profile S t x :=
  mul_nonneg (by positivity) (bell_pos _).le

lemma profile_int {S : ℝ} (hs : 0 < S) (t) : Integrable (profile S t) :=
  (((integrable_comp_div_iff _ hs.ne').mpr bell_int).comp_sub_right t).const_mul _

lemma profile_mass {S : ℝ} (hs : 0 < S) (t) : (∫ x, profile S t x) = π := by
  unfold profile
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => bell (x / S)),
    Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul, bell_mass, inv_mul_cancel_left₀ hs.ne']

lemma energy_cap {f : ℝ → ℝ} {P S t : ℝ} (hf : Signal f) (hs : 0 < S) (hp : 0 ≤ P)
    (h : ∀ x, |f x| ≤ P * profile S t x) :
    (∫ x, f x^2) ≤ P^2 * S⁻¹ * π := by
  rw [← profile_mass hs t,← integral_const_mul]
  refine integral_mono hf.square ((profile_int hs _).const_mul _) fun x => ?_
  have he : profile S t x ≤ S⁻¹ := mul_le_of_le_one_right (by positivity) (bell_le _)
  rw [← sq_abs, sq]
  exact (mul_le_mul ((h x).trans (mul_le_mul_of_nonneg_left he hp)) (h x) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma local_cap {S P D V t x y : ℝ} (hs : 0 < S) (hp : 0 < P)
    (hd : 1 ≤ D) (hv : 1 ≤ V) (hy : |y| ≤ D * P * profile S t x) :
    |y| ≤ (2 * D * P / V) * profile (V*S) t x + (V^2 * S / P) * y^2 := by
  have hv0 : 0 < V := by linarith
  have hd0 : 0 < D := by linarith
  let z := (x-t)/S
  have he : (2 * D * P / V) * profile (V*S) t x =
      2 * D * P / (S * (V^2 + z^2)) := by
    unfold profile bell z
    field_simp
  rw [he]
  rcases le_total (z^2) (V^2) with h | h
  · have hl : P / (V^2*S) ≤ 2 * D * P / (S * (V^2 + z^2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ P*S by positivity),
        mul_le_mul_of_nonneg_right hd (show 0 ≤ P*V^2*S by positivity)]
    refine le_trans ?_ (add_le_add hl le_rfl)
    field_simp
    rw [← sq_abs y]
    linarith only [sq_nonneg (P - V^2*S*|y|),
      mul_nonneg (show 0 ≤ P*V^2*S by positivity) (abs_nonneg y)]
  refine hy.trans (le_add_of_le_of_nonneg ?_ (by positivity))
  change D * P * (S⁻¹ * (1/(1+z^2))) ≤ _
  rw [show D * P * (S⁻¹ * (1/(1+z^2))) = D * P / (S * (1+z^2)) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ D*P*S by positivity),
    show 0 ≤ D*P*S by positivity]

theorem local_mass {S P D V t : ℝ} {g : ℝ → ℝ} (hg : Signal g)
    (hs : 0 < S) (hp : 0 < P) (hd : 1 ≤ D) (hv : 1 ≤ V)
    (h : ∀ x, |g x| ≤ D * P * profile S t x)
    (he : (∫ x, g x^2) ≤ (1/V^2)^2 * (P^2 * S⁻¹ * π)) :
    mass g ≤ (2 * D + 1) * π / V * P := by
  have hv0 : 0 < V := by linarith
  have hvs := mul_pos hv0 hs
  have hl := integral_mono hg.int.abs (((profile_int hvs t).const_mul (2 * D * P / V)).add
    (hg.square.const_mul (V^2*S/P))) (fun x => local_cap hs hp hd hv (h x))
  simp only [Pi.add_apply] at hl
  rw [integral_add ((profile_int hvs t).const_mul _) (hg.square.const_mul _),
    integral_const_mul,integral_const_mul,profile_mass hvs] at hl
  refine hl.trans (le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ V^2*S/P))) ?_)
  field_simp
  nlinarith

end
end Astra.Analysis
#print axioms Astra.Analysis.local_mass
