import Astra.Euler

/-! # Implicit differentiation modulo Xⁿ

If R(X,f) vanishes modulo Xⁿ and B = R_Y(X,f), the i-th Euler
derivative of f times B^(2i) is given by a bivariate polynomial of
controlled degrees. No division in the truncated ring is required.
-/
open Polynomial Finset Astra.Fourier
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K] {R : BiPoly K} {f : K[X]} {n k e : ℕ}

def red (n : ℕ) := Ideal.Quotient.mk (Ideal.span ({X^n} : Set K[X]))

lemma zero_iff (p : K[X]) : red n p = 0 ↔ X^n ∣ p := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

lemma theta_congr {p q : K[X]} (h : red n p = red n q) :
    red n (theta p) = red n (theta q) := by
  rw [← sub_eq_zero,← map_sub,zero_iff,X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_sub,theta_coeff,theta_coeff,← sub_mul,← coeff_sub,h i hi,zero_mul]

def tangent (R P : BiPoly K) := derivative R * dx P - dx R * derivative P

lemma tangent_rule (h : X^n ∣ R.eval f) (P : BiPoly K) :
    red n ((tangent R P).eval f) =
      red n ((derivative R).eval f * theta (P.eval f)) := by
  have ht := theta_congr ((zero_iff _).mpr h |>.trans (map_zero _).symm)
  rw [chain] at ht
  have hz : theta (0:K[X]) = 0 := by simp [theta]
  rw [hz,map_zero,map_add,map_mul] at ht
  simp only [tangent,eval_sub,eval_mul,chain,map_sub,map_mul,map_add]
  rw [eq_neg_of_add_eq_zero_left ht]
  ring

def step (R P : BiPoly K) (j : ℕ) :=
  derivative R * tangent R P - j * (P * tangent R (derivative R))

lemma step_rule (h : X^n ∣ R.eval f) {P : BiPoly K} {g : K[X]} {j : ℕ}
    (hp : red n (P.eval f) = red n ((derivative R).eval f ^ j * g)) :
    red n ((step R P j).eval f) =
      red n ((derivative R).eval f ^ (j+2) * theta g) := by
  have ht := theta_congr hp
  rw [theta_mul,theta_pow] at ht
  simp only [step,eval_sub,eval_mul,eval_natCast,map_sub,map_mul,map_natCast,
    tangent_rule h,ht,hp,map_pow,map_add]
  cases j with
  | zero => simp [sq,mul_assoc]
  | succ j =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

def jet (R : BiPoly K) : ℕ → BiPoly K
  | 0 => X
  | i+1 => step R (jet R i) (2*i)

lemma jet_rule (h : X^n ∣ R.eval f) (i : ℕ) :
    red n ((jet R i).eval f) =
      red n ((derivative R).eval f ^ (2*i) * (theta^[i] f)) := by
  induction i with
  | zero => simp [jet]
  | succ i ih =>
    rw [jet, Nat.mul_succ,Function.iterate_succ_apply']
    exact step_rule h ih

lemma Width.tangent' {P : BiPoly K} {d : ℕ} (h : Width R e) (hp : Width P d) :
    Width (tangent R P) (e+d) :=
  (h.dy.mul hp.dx').sub (h.dx'.mul hp.dy)

lemma tangent_deg (R P : BiPoly K) :
    (tangent R P).natDegree ≤ R.natDegree + P.natDegree := by
  have := natDegree_derivative_le R
  have := natDegree_derivative_le P
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (by omega) (dx_degree _)))
    (natDegree_mul_le.trans (Nat.add_le_add (dx_degree _) (by omega))))

lemma jet_bounds (hk : R.natDegree = k) (he : Width R e) (i : ℕ) :
    Width (jet R i) (2*i*e) ∧ (jet R i).natDegree ≤ 1 + 2*i*k := by
  induction i with
  | zero =>
    refine ⟨fun j => ?_,by simp [jet]⟩
    rw [jet,coeff_X]; split <;> simp
  | succ i ih =>
    have ht := tangent_deg R (jet R i)
    have ht' := tangent_deg R (derivative R)
    have hd := natDegree_derivative_le R
    rw [jet,step]
    constructor
    · exact ((he.dy.mul (he.tangent' ih.1)).mono (by ring_nf; omega)).sub
        (((ih.1.mul (he.tangent' he.dy)).nsmul' _).mono (by ring_nf; omega))
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans (by have := ih.2; rw [Nat.mul_succ,add_mul]; omega)
      · rw [← map_natCast C]
        exact (natDegree_C_mul_le _ _).trans
          (natDegree_mul_le.trans (by have := ih.2; rw [Nat.mul_succ,add_mul]; omega))

end
end Astra.Sparse
#print axioms Astra.Sparse.jet_rule
