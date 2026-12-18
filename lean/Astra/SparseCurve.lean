import Astra.Stretch
import Astra.SparseGoal

/-! # Sparse approximations to algebraic branches

If R(X,Y) is irreducible of Y-degree between 2 and b, and R(X,f)
vanishes modulo Xⁿ, then n is at most a constant depending only on b
times the X-degree and one plus the number of terms in f.
-/
open Polynomial Finset Astra.Fourier
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K] {b e n : ℕ} {f : K[X]} {R : BiPoly K}

lemma no_poly_root (hir : Irreducible R) (hk : 2 ≤ R.natDegree) (g : K[X]) :
    R.eval g ≠ 0 := by
  intro h
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show R.IsRoot g from h)
  have hQu := (hir.isUnit_or_isUnit hQ).resolve_left (not_isUnit_X_sub_C _)
  have hd := natDegree_mul_le (p := X - C g) (q := Q)
  rw [← hQ,natDegree_X_sub_C,natDegree_eq_zero_of_isUnit hQu] at hd
  omega


lemma geometric_terms (hir : Irreducible R) (hk : 2 ≤ R.natDegree)
    (hb : R.natDegree ≤ b) (he : Width R e) (h : X^n ∣ R.eval f)
    (L : ℕ) (hl : e + b*L < n) :
    ∃ j ∈ f.support, L < j ∧ j ≤ e+b*L := by
  by_contra! hgap
  let g := pack (fun j : Fin (L+1) => f.coeff j)
  have hd : g.natDegree ≤ L := by
    unfold g pack
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  have heq : X^(e+b*L+1) ∣ f-g := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases hle : i ≤ L
    · exact (pack_coeff (fun j : Fin (L+1) => f.coeff j) ⟨i,by omega⟩).symm
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hle))]
    by_contra hne
    have := hgap i (mem_support_iff.mpr hne) (by omega)
    omega
  have hdv := heq.trans (sub_dvd_eval_sub f g R)
  have heval : X^(e+b*L+1) ∣ R.eval g :=
    (dvd_sub_right ((pow_dvd_pow X hl).trans h)).mp hdv
  have hi := natDegree_le_of_dvd heval (no_poly_root hir hk g)
  rw [natDegree_X_pow] at hi
  have hu : (R.eval g).natDegree ≤ e + b*L := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hb)]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans
      (Nat.add_le_add (he _) (natDegree_pow_le.trans (Nat.mul_le_mul
        (Nat.le_of_lt_succ (mem_range.mp hj)) hd)))
  omega

theorem sparse_curve [CharZero K] : SparseCurve K := by
  intro b
  refine ⟨((2*b+2)^(b+1)+2)*(1+cost b),by exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro R f n e hir hk hb he h
  let k := R.natDegree
  obtain ⟨a,hne,ha,hODE⟩ := ode hir rfl (by omega) he h
  have hs := (starts_le a hne ha hODE).trans hb
  have hc : cost k ≤ 1 + cost b := by
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold cost k
    gcongr
  let m := f.support.card
  let W := (1+cost b)*(m+1)*e
  have h1 : 1 ≤ 1+cost b := by omega
  have h2 : cost k ≤ (1+cost b)*(m+1) := hc.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd : cost k * e ≤ W := Nat.mul_le_mul_right e h2
  have hew : e ≤ W := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : m * (cost k*e) ≤ W := by
    rw [← mul_assoc,mul_comm m]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (by omega))
  exact (stretch _ _ _ _ b W hd hew ht hs (geometric_terms hir hk hb he h)).trans_eq
    (by unfold W m; ring)

end
end Astra.Sparse
#print axioms Astra.Sparse.sparse_curve
