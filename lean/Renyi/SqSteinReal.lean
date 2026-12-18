import Renyi.SqLaw

/-! # An elementary potential for small-ball probabilities

The bounded increasing function bend replaces the usual Fourier
estimate. Its divided differences control a positive kernel at all
arguments, including intervals crossing zero.
-/
open Real
namespace Astra.Square
noncomputable section

def bend (w x : ℝ) := w*x/(w+|x|)
def pot (w x : ℝ) := w^2/(w+|x|)^2

variable {w : ℝ}
lemma pot_pos (hw : 0 < w) (x : ℝ) : 0 < pot w x := by unfold pot; positivity
lemma pot_one (x : ℝ) : pot 1 x = 1/(1+|x|)^2 := by simp [pot]
lemma pot_le (hw : 0 < w) (x : ℝ) : pot w x ≤ 1 := by
  unfold pot
  rw [div_le_one (by positivity)]
  gcongr
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma pot_rescale (hw : 0 < w) (x : ℝ) : pot 1 (x/w) = pot w x := by
  rw [pot_one,pot,abs_div,abs_of_pos hw]
  field_simp

lemma pot_near (hw : 0 < w) {x y : ℝ} (h : |x-y| ≤ w) :
    pot w x ≤ 4 * pot w y := by
  have h1 : w+|y| ≤ 2*(w+|x|) := by
    linarith [abs_sub_abs_le_abs_sub y x,abs_sub_comm x y,abs_nonneg x]
  unfold pot
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ w+|y|) h1 2) (sq_nonneg w)]

lemma bend_bound (hw : 0 < w) (x : ℝ) : |bend w x| ≤ w := by
  rw [bend,abs_div,abs_of_pos (by positivity : 0 < w+|x|),abs_mul,abs_of_pos hw,
    div_le_iff₀ (by positivity)]
  nlinarith

private lemma cross_nn (x y : ℝ) : 0 ≤ (x-y)*(x*|y|-y*|x|) := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,mul_comm x y,sub_self,mul_zero]
  · rw [abs_of_nonneg hx,abs_of_nonpos hy]
    apply mul_nonneg (by linarith)
    nlinarith
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    nlinarith
  rw [abs_of_nonpos hx,abs_of_nonpos hy]
  exact le_of_eq (by ring)

lemma bend_lower (hw : 0 < w) (x u : ℝ) (hu : |u| ≤ w) :
    u^2 * pot w x ≤ 2 * (u * (bend w (x+u)-bend w x)) := by
  have h1 : w+|x+u| ≤ 2*(w+|x|) := by
    linarith [abs_add_le x u,abs_nonneg x]
  have ht : u^2 * pot w x ≤ 2 * (u^2*w^2/((w+|x+u|)*(w+|x|))) := by
    unfold pot
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (w+|x|)*u^2*w^2)]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold bend
  field_simp
  have hh := cross_nn (x+u) x
  linarith only [hh]

private lemma bend_far (hw : 0 < w) (a u : ℝ) (ha : 2*|u| ≤ |a|) :
    |a|^2 * |bend w (a+u) - bend w a| ≤ 2 * w^2 * |u| := by
  have h1 : |a| ≤ 2*|a+u| := by
    have h := abs_sub_le a (a+u) 0
    rw [sub_zero,sub_zero,show a-(a+u) = -u by ring,abs_neg] at h
    linarith
  have he : |bend w (a+u) - bend w a| = w^2*|u| / ((w+|a+u|)*(w+|a|)) := by
    have hs : (a+u)*|a| = a*|a+u| := by
      rcases le_total 0 a with h|h
      · rw [abs_of_nonneg h] at ha ⊢
        rw [abs_of_nonneg (by linarith [neg_le_abs u] : 0 ≤ a + u),mul_comm]
      rw [abs_of_nonpos h] at ha ⊢
      rw [abs_of_nonpos (by linarith [le_abs_self u] : a+u ≤ 0)]
      ring
    have h0 : bend w (a+u) - bend w a = w^2*u / ((w+|a+u|)*(w+|a|)) := by
      unfold bend
      field_simp
      linarith only [hs]
    rw [h0,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < (w+|a+u|)*(w+|a|))]
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : |a|^2 ≤ 2*((w+|a+u|)*(w+|a|)) := by
    have h2 := mul_le_mul (show |a| ≤ 2*(w+|a+u|) by linarith)
      (show |a| ≤ w+|a| by linarith) (abs_nonneg _) (by positivity)
    linarith only [h2]
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ w^2*|u|)]

lemma bend_upper (hw : 0 < w) (hw1 : w ≤ 1) (a u : ℝ) :
    (1+|a|)^2 * (u * (bend w (a+u) - bend w a)) ≤ 20 * w * (1+u^4) := by
  let d := bend w (a+u) - bend w a
  have hu : |d| ≤ 2*w := by
    unfold d
    linarith [abs_sub (bend w (a+u)) (bend w a),bend_bound hw (a+u),bend_bound hw a]
  have hv : |u| ≤ 1+u^4 := by
    nlinarith [sq_nonneg (|u|-1),sq_abs u,sq_nonneg (u^2-1)]
  have h2 : |u|^2 ≤ 1+u^4 := by rw [sq_abs]; nlinarith [sq_nonneg (u^2-1)]
  have h3 : |u|^3 ≤ 1+u^4 := by nlinarith [sq_nonneg (|u|^2-|u|),show |u|^4 = u^4 by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  have hh : |a|^2*(|u| * |d|) ≤ 8*w*(1+u^4) := by
    rcases le_total (2*|u|) |a| with ht|ht
    · have e : |a|^2*|d| ≤ 2*w^2*|u| := bend_far hw a u ht
      have e1 : w^2 ≤ w := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right e (abs_nonneg u),
        mul_le_mul_of_nonneg_left e1 (sq_nonneg |u|),mul_le_mul_of_nonneg_left h2 hw.le,
        mul_pos hw (by positivity : 0 < 1+u^4)]
    have h4 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 2) hu
      (abs_nonneg _) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right h4 (abs_nonneg u),
      mul_le_mul_of_nonneg_left h3 hw.le]
  have h4 : (1+|a|)^2 ≤ 2 + 2*|a|^2 := by nlinarith [sq_nonneg (1-|a|)]
  have h5 : u*d ≤ |u| * |d| := by rw [← abs_mul]; exact le_abs_self _
  exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg (1+|a|))).trans
    ((mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ |u| * |d|)).trans (by
      linarith only [hh,mul_le_mul_of_nonneg_left hu (abs_nonneg u),
        mul_le_mul_of_nonneg_left hv hw.le]))

lemma pot_crude (hw : 0 < w) (hw1 : w ≤ 1) (a u : ℝ) :
    pot w (a+u) ≤ 2 * (1+u^2) * pot 1 a := by
  have h1 : 1+|a| ≤ (1+|a+u|)*(1+|u|) := by
    have ht := abs_sub_le a (a+u) 0
    rw [sub_zero,sub_zero,show a-(a+u) = -u by ring,abs_neg] at ht
    nlinarith [mul_nonneg (abs_nonneg (a+u)) (abs_nonneg u)]
  have h2 : w * (1+|a|) ≤ (w+|a+u|)*(1+|u|) := by
    have h3 : w*(1+|a+u|) ≤ w+|a+u| := by nlinarith [abs_nonneg (a+u)]
    linarith only [mul_le_mul_of_nonneg_left h1 hw.le,
      mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1+|u|)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [pot_one,pot,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (1+|u|)^2 ≤ 2*(1+u^2) := by nlinarith [sq_nonneg (1-|u|),sq_abs u]
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg (w+|a+u|))]

end
end Astra.Square
