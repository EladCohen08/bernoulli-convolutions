import Astra.Implicit

/-! # A differential equation of bounded width for a truncated algebraic branch -/
open Polynomial Finset Astra.Fourier
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K] {R : BiPoly K} {f : K[X]} {n k e : ℕ}

lemma red_eval {P : BiPoly K} (h : X^n ∣ R.eval f) (hp : R ∣ P) :
    red n (P.eval f) = 0 := by
  obtain ⟨S,rfl⟩ := hp
  rw [eval_mul,map_mul,(zero_iff _).mpr h,zero_mul]

lemma lose_degree {a g : K[X]} (ha : a ≠ 0) (hd : a.natDegree ≤ e)
    (h : red n (a*g) = 0) : X^(n-e) ∣ g := by
  by_cases hg : g = 0
  · simp [hg]
  have hv : n ≤ (a*g).natTrailingDegree := by
    by_contra! hlt
    exact (trailingCoeff_ne_zero.mpr (mul_ne_zero ha hg))
      (X_pow_dvd_iff.mp ((zero_iff _).mp h) _ hlt)
  rw [natTrailingDegree_mul ha hg] at hv
  have := a.natTrailingDegree_le_natDegree
  exact X_pow_dvd_iff.mpr fun i hi => coeff_eq_zero_of_lt_natTrailingDegree (by omega)

def cost (k : ℕ) := (2*k*k+2)*(2*k)

/-- A polynomial linear combination of the first k Euler derivatives
(including order zero) vanishes to order n − O_k(e). -/
theorem ode [CharZero K] (hir : Irreducible R) (hk : R.natDegree = k)
    (hk0 : 0 < k) (he : Width R e) (h : X^n ∣ R.eval f) :
    ∃ a : Fin (k+1) → K[X], (∃ i, a i ≠ 0) ∧ (∀ i, (a i).natDegree ≤ cost k * e) ∧
      X^(n-cost k * e) ∣ ∑ i, a i * (theta^[(i:ℕ)] f) := by
  let B := derivative R
  let P := fun i : Fin (k+1) => jet R i * B^(2*(k-i.val))
  let d := 1 + 2*k*k
  have hd : k ≤ d := by unfold d; nlinarith
  have hw : e ≤ 2*k*e := Nat.le_mul_of_pos_left e (by omega)
  have hdy : ∀ i, (P i).natDegree ≤ d := by
    intro i
    have hh := (jet_bounds hk he i).2
    have hdk : B.natDegree ≤ k := (natDegree_derivative_le R).trans (by omega)
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add hh (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdk))).trans
    unfold d
    rw [add_assoc,← add_mul,← mul_add,Nat.add_sub_of_le (by omega)]
  have hdx : ∀ i, Width (P i) (2*k*e) := by
    intro i
    apply ((jet_bounds hk he i).1.mul (he.dy.pow _)).mono
    rw [← add_mul,← mul_add,Nat.add_sub_of_le (by omega)]
  obtain ⟨a,hne,ha,hdiv⟩ := mod_relation R hir.ne_zero hk (he.mono hw) P hd hdy hdx
  have hc : (d+1)*(2*k*e) = cost k * e := by unfold cost d; ring
  refine ⟨a,hne,fun i => (ha i).trans_eq hc,?_⟩
  let g := ∑ i, a i * (theta^[(i:ℕ)] f)
  have hjet (i : Fin (k+1)) :
      red n ((P i).eval f) = red n (B.eval f ^ (2*k) * (theta^[(i:ℕ)] f)) := by
    have hj := jet_rule h (i:ℕ)
    have hs : 2*k = 2*i.val + 2*(k-i.val) := by omega
    unfold P B
    rw [eval_mul,eval_pow,map_mul,hj,← map_mul,hs,pow_add,mul_right_comm]
  have hg : red n (B.eval f ^ (2*k) * g) = 0 := by
    have hr := red_eval h hdiv
    rw [eval_finsetSum,map_sum] at hr
    unfold g
    rw [mul_sum,map_sum]
    refine Eq.trans (sum_congr rfl ?_) hr
    intro i _
    rw [eval_mul,eval_C,map_mul (red n) (a i),hjet,← map_mul,mul_left_comm]
  obtain ⟨c,hc0,hcd,V,hV⟩ := short_discriminant R hir hk hk0 he
  have hcv := red_eval h hV
  rw [eval_add,eval_C,eval_mul,map_add,map_mul] at hcv
  have hcc : red n c = red n (-V.eval f * B.eval f) := by
    rw [map_mul,map_neg,eq_neg_of_add_eq_zero_left hcv]
    unfold B; ring
  have hdeg : (c^(2*k)).natDegree ≤ cost k * e := by
    apply natDegree_pow_le.trans
    apply (Nat.mul_le_mul_left _ hcd).trans
    rw [← mul_assoc, cost,mul_comm (2*k)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
  apply lose_degree (pow_ne_zero (2*k) hc0) hdeg
  change red n (c^(2*k)*g) = 0
  rw [map_mul,map_pow,hcc,← map_pow,← map_mul,mul_pow,mul_assoc,map_mul,hg,mul_zero]

end
end Astra.Sparse
#print axioms Astra.Sparse.ode
