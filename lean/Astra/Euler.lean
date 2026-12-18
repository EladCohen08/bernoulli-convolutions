import Astra.CurveRelation

/-! # The Euler operator and its bivariate chain rule

The operator X d/dX preserves the ideal (Xⁿ). This lets us differentiate
a congruence to any order without lowering its precision.
-/
open Polynomial Finset Astra.Fourier
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K]

def theta (p : K[X]) := X * derivative p

lemma theta_coeff (p : K[X]) (i : ℕ) : (theta p).coeff i = p.coeff i * i := by
  cases i with
  | zero => simp [theta]
  | succ i => simp [theta,coeff_derivative]

lemma theta_mul (p q : K[X]) : theta (p*q) = theta p*q + p*theta q := by
  simp only [theta,derivative_mul]
  ring

lemma theta_pow (p : K[X]) (i : ℕ) :
    theta (p^i) = i * p^(i-1) * theta p := by
  unfold theta
  rw [derivative_pow,map_natCast]
  ring

lemma theta_deg (p : K[X]) : (theta p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [theta_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

def dx (R : BiPoly K) : BiPoly K :=
  ∑ j ∈ range (R.natDegree+1), C (theta (R.coeff j)) * X^j

lemma dx_coeff (R : BiPoly K) (i : ℕ) : (dx R).coeff i = theta (R.coeff i) := by
  simp only [dx,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range]
  split
  · rfl
  next h =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i)]
    simp [theta]

lemma dx_degree (R : BiPoly K) : (dx R).natDegree ≤ R.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dx_coeff,coeff_eq_zero_of_natDegree_lt hi]
  simp [theta]

lemma chain (R : BiPoly K) (f : K[X]) :
    theta (R.eval f) = (dx R).eval f + (derivative R).eval f * theta f := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : dx (p+q) = dx p + dx q := by
      apply AddMonoidAlgebra.ext; ext i : 1
      simp [dx_coeff,theta,mul_add]
    rw [h,eval_add,show theta (p.eval f + q.eval f) = theta (p.eval f) + theta (q.eval f)
      by simp [theta,mul_add],hp,hq,map_add,eval_add,eval_add]
    ring
  | monomial n a =>
    have h : dx (monomial n a) = monomial n (theta a) := by
      apply AddMonoidAlgebra.ext; ext i : 1
      rw [dx_coeff]
      by_cases hn : n = i <;> simp [coeff_monomial,hn,theta]
    rw [h,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,
      theta_mul,theta_pow,derivative_mul,derivative_C,derivative_pow,derivative_X]
    simp
    ring

variable {R S : BiPoly K} {e d : ℕ}

lemma Width.mono (h : Width R e) (h' : e ≤ d) : Width R d := fun i => (h i).trans h'

lemma Width.dx' (h : Width R e) : Width (dx R) e := by
  intro i
  rw [dx_coeff]
  exact (theta_deg _).trans (h _)

lemma Width.mul (h : Width R e) (h' : Width S d) : Width (R*S) (e+d) := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h _) (h' _))

lemma Width.sub (h : Width R e) (h' : Width S e) : Width (R-S) e := by
  intro i
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h _) (h' _))

lemma Width.pow (h : Width R e) (m : ℕ) : Width (R^m) (m*e) := by
  induction m with
  | zero => intro i; simp [coeff_one]; split <;> simp
  | succ m ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

lemma Width.nsmul' (h : Width R e) (m : ℕ) : Width ((m : BiPoly K) * R) e := by
  intro i
  rw [← map_natCast C,coeff_C_mul,← map_natCast C]
  exact (natDegree_C_mul_le _ _).trans (h _)

end
end Astra.Sparse
#print axioms Astra.Sparse.chain
