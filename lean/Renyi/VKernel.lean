import Renyi.VStrict
import Renyi.Binary
import Renyi.SqInput

/-! # The smoothed absolute cosine as a half penalty -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
def fair := Renyi.binary (by norm_num : (0:ℝ)<1/2) (by norm_num)
def fee (u t : ℝ) := penalty fair 1 u t / 2
variable {p u : ℝ}

lemma two_factor (hp : 0 < p) (hu : p < 1) (t : ℝ) :
    pure (Renyi.binary hp hu) 1 t = 1 - 4*p*(1-p) + 4*p*(1-p)*cos (π*t)^2 := by
  rw [Square.pure,Many.factor_sq]
  simp [Renyi.binary,Density.wt,Density.dig,angle]
  rw [show t*(2*π) = 2*(π*t) by ring,cos_two_mul]
  ring

lemma factor_fair (t : ℝ) : pure fair 1 t = cos (π*t)^2 := by
  unfold fair
  rw [two_factor]
  ring

lemma mix_fair (u t : ℝ) : Square.mixed fair 1 u t = 1-u+u*cos (π*t)^2 := by
  rw [Square.mixed,factor_fair]

lemma fee_exp (hu : 0 < u) (hv : u < 1) (x : ℝ) : exp (-fee u x) = smoothed u x := by
  rw [fee,penalty,neg_div,neg_neg,exp_half,exp_log (mixed_pos fair 1 hu hv x),mix_fair,smoothed]

lemma fee_period (u x : ℝ) (b : ℤ) : fee u (x+b) = fee u x := by
  rw [fee,fee,penalty,penalty,mix_fair,mix_fair]
  have ht : cos (π*(x+b))^2 = cos (π*x)^2 := by
    have he : 2*(π*(x+b)) = 2*(π*x)+ (b:ℝ)*(2*π) := by ring
    have hh := congrArg cos he
    rw [cos_add_int_mul_two_pi,cos_two_mul,cos_two_mul] at hh
    linarith
  rw [ht]

lemma mix_change (hu : 0 < u) (x y : ℝ) :
    Square.mixed fair 1 u x - Square.mixed fair 1 u y ≤ u*π*|x-y| := by
  rw [mix_fair,mix_fair,add_sub_add_left_eq_sub,← mul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu.le
  have h := (le_abs_self _).trans (abs_cos_sub_cos_le (2*(π*x)) (2*(π*y)))
  rw [cos_two_mul,cos_two_mul,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma fee_lip (hu : 0 < u) (hv : u < 1) (x y : ℝ) :
    |fee u x - fee u y| ≤ (u*π/(1-u)/2) * |x-y| := by
  have he (a b : ℝ) := log_error (mixed_pos fair 1 hu hv a) (mixed_floor fair 1 hu b)
    (sub_pos.mpr hv) (by positivity) (mix_change hu a b)
  have hh := he y x
  rw [abs_sub_comm y x] at hh
  rw [fee,fee,penalty,penalty,div_mul_eq_mul_div,div_mul_eq_mul_div,abs_le]
  constructor <;> linarith only [he x y,hh]

lemma suitable (hu : 0 < u) (hv : u < 1) : Suitable (fee u) (u*π/(1-u)/2) := by
  have h := sub_pos.mpr hv
  exact ⟨fun x => div_nonneg (penalty_nn fair 1 hu hv x) (by norm_num),
    by rw [fee,penalty_zero,zero_div],fee_period u,by positivity,fee_lip hu hv⟩

end Path

end
end Astra.Dyad
