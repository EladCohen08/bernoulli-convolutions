import Renyi.XTransfer

/-! # The trace of a polynomial over the three inverse branches -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Cert
open Astra.Dyad.Path

def coord (z : ℝ) := cos (2*(π*z))
def cub (y : ℝ) := 4*y^3-3*y
def dbl (y : ℝ) := 2*y^2-1
lemma coord_bound (z : ℝ) : |coord z| ≤ 1 := abs_cos_le_one _
lemma dbl_bound {x : ℝ} (hx : |x| ≤ 1) : |dbl x| ≤ 1 := by
  have h : |x|^2 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  rw [sq_abs] at h
  unfold dbl
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

lemma coord_step (z : ℝ) (i : Letter) : cub (coord (step i z)) = dbl (coord z) := by
  rw [cub,dbl,coord,coord,← cos_three_mul,← cos_two_mul,
    show 3*(2*(π*step i z)) = 2*(2*(π*z)) + (digit i:ℝ)*(2*π) by unfold step; ring,
    cos_add_int_mul_two_pi]

lemma traces (z : ℝ) : ∑ i : Letter, coord (step i z) = 0 ∧
    ∑ i : Letter, coord (step i z)^2 = 3/2 := by
  let t := 2*(π*step 0 z)
  have h0 : coord (step 0 z) = cos t := rfl
  have h1 : coord (step 1 z) = -cos t / 2 - sin t * (√3/2) := by
    rw [coord,show 2*(π*step 1 z) = t + (π-π/3) by unfold t step digit; norm_num; ring,
      cos_add,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
    ring
  have h2 : coord (step 2 z) = -cos t / 2 + sin t * (√3/2) := by
    rw [coord,show 2*(π*step 2 z) = t + (π+π/3) by unfold t step digit; norm_num; ring,
      cos_add,cos_add,sin_add,cos_pi,sin_pi,cos_pi_div_three,sin_pi_div_three]
    ring
  rw [Fin.sum_univ_three,Fin.sum_univ_three,h0,h1,h2]
  constructor
  · ring
  linear_combination (3/2)*(sin_sq_add_cos_sq t) + (sin t)^2/2*(sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

/-- Reduce Q modulo 4 y³ − 3 y − t, then take the sum over its three roots. -/
lemma trace_poly {Q H A B C : ℝ → ℝ}
    (hq : ∀ x, Q x = A (cub x) + B (cub x)*x + C (cub x)*x^2)
    (hh : ∀ x, H x = 3*A (dbl x) + C (dbl x)*(3/2)) (z : ℝ) :
    ∑ i : Letter, Q (coord (step i z)) = H (coord z) := by
  simp_rw [hq,coord_step]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,(traces z).1,(traces z).2,
    hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

lemma zero_lt_poly {Q : ℝ → ℝ} (hc : Continuous Q) (h0 : 0 < Q 0)
    (he : ∀ x : ℝ, |x| ≤ 1 → 0 < Q x ^ 2) {x : ℝ} (hx : |x| ≤ 1) : 0 < Q x := by
  by_contra! h
  obtain ⟨y,hy,hz⟩ := intermediate_value_uIcc (a := x) (b := 0) hc.continuousOn (show 0 ∈ Set.uIcc (Q x) (Q 0) from
    Set.mem_uIcc_of_le h h0.le)
  have hh := he y (by
    exact abs_le.mpr ((Set.uIcc_subset_Icc (show x ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hx)
      (by norm_num : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1)) hy))
  rw [hz] at hh
  norm_num at hh

end Cert

end
end Astra.Dyad
