import Renyi.VPressure

/-! # A strict two-step contraction for the absolute cosine -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path

def c (i : Letter) (x : ℝ) := cos (π*step i x)
def costOne (x : ℝ) := ∑ i : Letter, |c i x|

lemma cosine_data (x : ℝ) : c 0 x + c 2 x = c 1 x ∧
    (∑ i : Letter, c i x ^ 2) = 3/2 := by
  let t := π*step 0 x
  have he : c 1 x = cos t / 2 - sin t * (√3/2) := by
    rw [c,show π*step 1 x = t + π/3 by unfold t step digit; norm_num; ring,
      cos_add,cos_pi_div_three,sin_pi_div_three]
    ring
  have hh : c 2 x = -cos t / 2 - sin t * (√3/2) := by
    rw [c,show π*step 2 x = t + (π-π/3) by unfold t step digit; norm_num; ring,
      cos_add,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
    ring
  constructor
  · rw [hh,he,show c 0 x = cos t by rfl]
    ring
  rw [Fin.sum_univ_three,hh,he,show c 0 x = cos t by rfl]
  linear_combination (3/2)*(sin_sq_add_cos_sq t) + (sin t)^2/2 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

lemma max_three {a b d : ℝ} (h : a+d=b) :
    |a|+|b|+|d| = 2 * max |a| (max |b| |d|) := by
  have hh : |a|+|b|+|d| = 2*|a| ∨ |a|+|b|+|d| = 2*|b| ∨ |a|+|b|+|d| = 2*|d| := by
    rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
      rcases le_total d 0 with hd|hd <;>
      simp only [abs_of_nonneg,abs_of_nonpos,ha,hb,hd] <;>
      first | left; linarith | right; left; linarith | right; right; linarith
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hd := abs_nonneg d
  rcases hh with h|h|h
  · rw [max_eq_left (show max |b| |d| ≤ |a| by apply max_le <;> linarith)]
    exact h
  · rw [max_eq_left (show |d| ≤ |b| by linarith),max_eq_right (show |a| ≤ |b| by linarith)]
    exact h
  rw [max_eq_right (show |b| ≤ |d| by linarith),max_eq_right (show |a| ≤ |d| by linarith)]
  exact h

lemma maximal (x : ℝ) : ∃ i : Letter, costOne x = 2*|c i x| := by
  rw [costOne,Fin.sum_univ_three,max_three (cosine_data x).1]
  rcases le_total |c 0 x| (max |c 1 x| |c 2 x|) with h|h
  · rw [max_eq_right h]
    rcases le_total |c 1 x| |c 2 x| with e|e
    · exact ⟨2,by rw [max_eq_right e]⟩
    exact ⟨1,by rw [max_eq_left e]⟩
  exact ⟨0,by rw [max_eq_left h]⟩

lemma one_le_two (x : ℝ) : costOne x ≤ 2 := by
  obtain ⟨i,h⟩ := maximal x
  rw [h,c]
  linarith [abs_cos_le_one (π*step i x)]

lemma one_eq (x : ℝ) (h : costOne x = 2) : cos (π*x) ^ 2 = 0 ∨ cos (π*x) ^ 2 = 1 := by
  obtain ⟨i,hi⟩ := maximal x
  let θ := π*step i x
  have hu : |cos θ| = 1 := by change costOne x = 2*|cos θ| at hi; linarith
  have ht : cos θ^2 = 1 := by rw [← sq_abs,hu,one_pow]
  have hv : cos (3*θ)^2 = 1 := by
    rw [cos_three_mul,show 4*cos θ^3-3*cos θ = cos θ by
      linear_combination 4*cos θ * ht,ht]
  rw [show 3*θ = 2*(π*x) + (digit i:ℝ)*π by unfold θ step; ring,cos_add,
    sin_int_mul_pi,cos_int_mul_pi,mul_zero,sub_zero,mul_pow] at hv
  have hh : ((-1:ℝ)^(digit i))^2 = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
  rw [hh,mul_one,cos_two_mul] at hv
  exact mul_eq_zero.mp (show cos (π*x)^2 * (cos (π*x)^2 - 1) = 0 by
    linarith) |>.imp_right sub_eq_zero.mp

end Path

end
end Astra.Dyad
