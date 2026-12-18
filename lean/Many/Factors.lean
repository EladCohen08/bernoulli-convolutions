import Many.Product
import Astra.Sahlsten

/-! # Only two atoms are needed in the Fourier estimate -/
open MeasureTheory Real Finset Polynomial
open scoped ComplexConjugate Classical
namespace Astra.Many
open Density
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

lemma factor_sq (θ : ℝ) : ‖factor A θ‖ ^ 2 =
    ∑ i, ∑ j, A.p i * A.p j * Real.cos (θ*(A.d i - A.d j)) := by
  let z (i : α) := (A.p i : ℂ) * Complex.exp (((θ*A.d i:ℝ):ℂ)*Complex.I)
  have h : ‖factor A θ‖ ^ 2 = ((∑ i, z i) * conj (∑ i, z i)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]; rfl
  rw [h,map_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have he : z i * conj (z j) = ((A.p i * A.p j : ℝ):ℂ) *
      Complex.exp (((θ*(A.d i-A.d j):ℝ):ℂ)*Complex.I) := by
    unfold z
    rw [map_mul, Complex.conj_ofReal,← Complex.exp_conj, mul_mul_mul_comm,← Complex.exp_add]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_sub]
    congr 2
    ring
  rw [he,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

lemma factor_gap (x δ : ℝ) (hδ : 0 ≤ δ) (hx : δ ≤ distZ x) :
    ‖factor A (2*π*x)‖^2 ≤ 1 - 8 * A.p A.left * A.p A.right * δ^2 := by
  let θ := 2*π*x
  let D (i j : α) := A.p i * A.p j * (1 - Real.cos (θ*(A.d i - A.d j)))
  have hn (i j) : 0 ≤ D i j := mul_nonneg (mul_pos (A.pos _) (A.pos _)).le
    (sub_nonneg.mpr (cos_le_one _))
  have h : D A.left A.right ≤ ∑ i, ∑ j, D i j :=
    (single_le_sum (fun j _ => hn A.left j) (mem_univ A.right)).trans
      (single_le_sum (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ A.left))
  have h0 : 8 * A.p A.left * A.p A.right * δ^2 ≤ D A.left A.right := by
    simp only [D,A.zero,A.one,zero_sub,mul_neg,mul_one,Real.cos_neg]
    have hk := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hx 2) (by norm_num : (0:ℝ) ≤ 8)).trans
        (one_sub_cos_ge x)) (mul_pos (A.pos A.left) (A.pos A.right)).le
    unfold θ
    linarith only [hk]
  refine le_sub_comm.mpr ((h0.trans h).trans_eq ?_)
  rw [factor_sq]
  simp only [D,mul_sub,mul_one,sum_sub_distrib,← mul_sum,A.total,θ]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma count (h0 : 0 ≤ lam) (h1 : lam < 1) (u δ : ℝ) (hδ : 0 ≤ δ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, δ ≤ distZ (u * lam ^ k)) :
    ‖charFun (law A lam) (2 * π * u)‖ ^ 2 ≤
      (1 - 8 * A.p A.left * A.p A.right * δ ^ 2) ^ S.card := by
  have h := norm_charFun_le_prod A h0 h1 (2 * π * u) S
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [← Finset.prod_pow, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k hk => ?_)
  rw [show 2 * π * u * lam ^ k = 2 * π * (u * lam ^ k) by ring]
  exact factor_gap A _ δ hδ (hS k hk)

end
end Astra.Many
#print axioms Astra.Many.count
