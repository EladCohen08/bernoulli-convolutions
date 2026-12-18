import Renyi.ORate

/-! # Summing a moving potential on an interval of lattice sites -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {D B β x y : ℝ}

lemma lattice_pot (hd : 1/4 ≤ D) (z : ℝ) (s : Finset ℤ) :
    ∑ v ∈ s, pot 1 (z - D*v) ≤ 16 * wire := by
  have hp : 0 < D := by linarith
  let k := ⌊z/D⌋
  have hk : D*k ≤ z := (le_div_iff₀' hp).mp (Int.floor_le _)
  have hk' : z < D*(k+1) := (div_lt_iff₀' hp).mp (Int.lt_floor_add_one _)
  have h1 (v : ℤ) : 1+|(↑(v-k):ℝ)| ≤ 4*(1+|z-D*v|) := by
    have h2 : D * |(↑(v-k):ℝ)| ≤ |z-D*v| + D := by
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,Int.cast_sub]
      rw [abs_le]
      constructor <;> linarith [le_abs_self (z-D*v),neg_le_abs (z-D*v)]
    have h3 : |(↑(v-k):ℝ)| ≤ 1+4*|z-D*v| := by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (z-D*v))]
    linarith
  have h2 (v : ℤ) : pot 1 (z-D*v) ≤ 16 * pot 1 (v-k:ℤ) := by
    rw [pot_one,pot_one,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    nlinarith only [sq_le_sq₀ (by positivity) (by positivity) |>.mpr (h1 v)]
  refine (sum_le_sum (fun v _ => h2 v)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht := summable_pot.sum_le_tsum (s.image fun i => i-k) (fun _ _ => (pot_pos one_pos _).le)
  rw [sum_image (fun _ _ _ _ h => sub_left_inj.mp h)] at ht
  exact ht

lemma pot_pair (hb : 0 < B) (h : |x/B - y| ≤ 1) :
    pot 1 x ≤ (8 * pot 1 x + 2/B^2) * pot 1 y := by
  have hh : |y| ≤ 1+|x|/B := by
    rw [← abs_of_pos hb,← abs_div]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,le_abs_self (x/B),neg_le_abs (x/B)]
  have he : (1+|y|)^2 ≤ 8+2*(1+|x|)^2/B^2 := by
    have h0 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|y|) (show 1+|y| ≤ 2+(1+|x|)/B by
      linarith [div_nonneg zero_le_one hb.le,show (1+|x|)/B = 1/B+|x|/B from add_div ..]) 2
    rw [mul_div_assoc,← div_pow]
    nlinarith [sq_nonneg (2-(1+|x|)/B)]
  rw [pot_one,pot_one,mul_one_div,le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
  rw [div_le_iff₀ (by positivity)]
  exact he.trans_eq (by field_simp)

lemma grid_dist {u v : ℤ} (hb : 0 < B) (hd : 1/4 ≤ D) (hu : D ≤ 1/2)
    (h : |(u:ℝ)-v/B| ≤ 2) (z : ℝ) : |(B*z-D*v)/B - (z-D*u)| ≤ 1 := by
  rw [show (B*z-D*v)/B - (z-D*u) = D*(u-v/B) by field_simp; ring,
    abs_mul,abs_of_pos (show 0 < D by linarith)]
  nlinarith

def latticeC := 128*wire+10

lemma latticeC_one : 1 ≤ latticeC := by unfold latticeC; linarith [wire_ge]

theorem lattice_local (hb : 1 ≤ B) (hd : 1/4 ≤ D) (hu : D ≤ 1/2) {s : Finset ℤ}
    {u : ℤ} (h : ∀ v ∈ s, |(u:ℝ) - v/B| ≤ 2) (z : ℝ) :
    ∑ v ∈ s, pot 1 (B*z-D*v) ≤ latticeC * pot 1 (z-D*u) := by
  have hp : 0 < B := by linarith
  have hs : (s.card:ℝ) ≤ 5*B := by
    refine (neighbors (z := B*u) (by positivity : 0 ≤ 2*B) (fun v hv => ?_)).trans (by linarith)
    rw [abs_sub_comm,← mul_div_cancel₀ (v:ℝ) hp.ne',← mul_sub,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (h _ hv) hp.le
  refine (sum_le_sum fun v hv => pot_pair hp (grid_dist hp hd hu (h v hv) z)).trans ?_
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pot_pos one_pos _).le
  have h0 : (s.card:ℝ) * (2/B^2) ≤ 10 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  unfold latticeC
  linarith [lattice_pot hd (B*z) s]

end
end Astra.Orders
