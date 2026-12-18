import Renyi.SqAtom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The square of a trigonometric sum

All frequencies are integers. No Fourier transform on an infinite
group is needed for the comparison estimates.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def tone (x : ℝ) (i j : ℕ) := cos (((i:ℝ)-j)*x)
def kernel (m : ℕ) (x : ℝ) := ∑ i ∈ range m, ∑ j ∈ range m, tone x i j

lemma kernel_sq (m : ℕ) (x : ℝ) :
    kernel m x = (∑ i ∈ range m, cos (i*x))^2 + (∑ i ∈ range m, sin (i*x))^2 := by
  simp only [kernel,tone,sub_mul,cos_sub,sum_add_distrib,← mul_sum,← sum_mul,sq]

lemma kernel_nonneg (m : ℕ) (x : ℝ) : 0 ≤ kernel m x := by rw [kernel_sq]; positivity

lemma kernel_shift (m : ℕ) (c x : ℝ) :
    (∑ i ∈ range m, ∑ j ∈ range m, cos ((c + ((i:ℝ)-j))*x)) = cos (c*x) * kernel m x := by
  have hs : (∑ i ∈ range m, ∑ j ∈ range m, sin (((i:ℝ)-j)*x)) = 0 := by
    simp only [sub_mul,sin_sub,sum_sub_distrib,← mul_sum,← sum_mul]
    ring
  simp only [kernel,tone,add_mul,cos_add,sum_sub_distrib,← mul_sum,hs,mul_zero,sub_zero]

lemma kernel_lower {m : ℕ} {R x : ℝ} (hm : ∀ i ∈ range m, (i:ℝ) ≤ R)
    (h : R * |x| ≤ 1) : (m:ℝ)^2 / 2 ≤ kernel m x := by
  have he (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range m) :
      1/2 ≤ tone x i j := by
    have h1 : |(i:ℝ)-j| ≤ R := abs_le.mpr (by
      constructor <;> linarith [hm i hi,hm j hj,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j])
    have h2 : |((i:ℝ)-j)*x| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans h
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    unfold tone
    linarith [one_sub_sq_div_two_le_cos (x := ((i:ℝ)-j)*x)]
  refine le_trans ?_ (sum_le_sum (s := range m) fun i hi =>
    sum_le_sum (s := range m) (he i hi))
  rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma kernel_le (m : ℕ) (x : ℝ) : kernel m x ≤ (m:ℝ)^2 := by
  refine (sum_le_sum (s := range m) fun i _ =>
    sum_le_sum (s := range m) fun j _ => (show tone x i j ≤ 1 from cos_le_one _)).trans ?_
  simp [sq]

lemma kernel_identity (m : ℕ) (x : ℝ) :
    2*(1-cos x)*kernel m x = 2*(1-cos (m*x)) := by
  have he (i j : ℕ) : 2*(1-cos x)*tone x i j =
      (tone x (i+1) (j+1) - tone x i (j+1)) -
      (tone x (i+1) j - tone x i j) := by
    unfold tone
    push_cast
    rw [add_sub_add_right_eq_sub,show ((i:ℝ)-(j+1))*x = (i-j)*x-x by ring,
      show ((i:ℝ)+1-j)*x = (i-j)*x+x by ring,cos_sub,cos_add]
    ring
  unfold kernel
  simp only [mul_sum,he]
  have h1 (i : ℕ) :
      ∑ j ∈ range m, ((tone x (i+1) (j+1)-tone x i (j+1)) -
      (tone x (i+1) j-tone x i j)) =
      (tone x (i+1) m-tone x i m) - (tone x (i+1) 0-tone x i 0) :=
    sum_range_sub (fun j => tone x (i+1) j-tone x i j) m
  simp_rw [h1]
  rw [sum_sub_distrib,sum_range_sub (fun i => tone x i m),sum_range_sub (fun i => tone x i 0)]
  simp only [tone,sub_self,zero_mul,cos_zero,Nat.cast_zero,sub_zero,zero_sub,neg_mul,cos_neg]
  ring

lemma kernel_decay (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    x^2 * kernel m x ≤ 16 := by
  have hp : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hq : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four]
  have h := cos_le_one_sub_mul_cos_sq (hx.trans hp)
  have h1 : x^2 ≤ 8*(1-cos x) := by linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
  linarith only [kernel_identity m x,neg_one_le_cos (m*x),
    mul_le_mul_of_nonneg_right h1 (kernel_nonneg m x)]

end
end Astra.Square
