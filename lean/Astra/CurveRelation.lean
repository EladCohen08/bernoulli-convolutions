import Astra.ShortRelation

/-! # Linear dependence modulo an algebraic curve

Adjoin shifts of the equation R to the supplied columns. Elimination
has a cost linear in the X-degree for fixed Y-degree.
-/
open Polynomial Finset Astra.Fourier
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K] {k d e : ℕ}

def Width (R : BiPoly K) (e : ℕ) : Prop := ∀ j, (R.coeff j).natDegree ≤ e

lemma Width.shift {R : BiPoly K} (h : Width R e) (i : ℕ) : Width (X^i * R) e := by
  intro j
  rw [mul_comm,coeff_mul_X_pow']
  split
  · exact h _
  simp

lemma mod_relation (R : BiPoly K) (hR : R ≠ 0) (hk : R.natDegree = k)
    (he : Width R e) (P : Fin (k+1) → BiPoly K) (hd : k ≤ d)
    (hy : ∀ i, (P i).natDegree ≤ d) (hx : ∀ i, Width (P i) e) :
    ∃ a : Fin (k+1) → K[X], (∃ i, a i ≠ 0) ∧ (∀ i, (a i).natDegree ≤ (d+1)*e) ∧
      R ∣ ∑ i, C (a i) * P i := by
  let T : Fin (k+1) ⊕ Fin (d+1-k) → BiPoly K :=
    Sum.elim P (fun j => X^(j:ℕ)*R)
  have hcard : d+1 < Fintype.card (Fin (k+1) ⊕ Fin (d+1-k)) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  have hdeg : ∀ i, (T i).natDegree ≤ d := by
    rintro (i|i)
    · exact hy i
    change (X^(i:ℕ)*R).natDegree ≤ d
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have hdeg' : ∀ i, Width (T i) e := by
    rintro (i|i)
    · exact hx i
    exact he.shift _
  obtain ⟨a,hne,hb,hzero⟩ := short_relation T hcard hdeg hdeg'
  let b := fun i : Fin (d+1-k) => a (.inr i)
  let c := fun i : Fin (k+1) => a (.inl i)
  have heq : (∑ i, C (c i) * P i) + pack b * R = 0 := by
    rw [Fintype.sum_sum_type] at hzero
    simpa only [pack,← C_mul_X_pow_eq_monomial, sum_mul,mul_assoc,T,Sum.elim_inl,
      Sum.elim_inr,b,c] using hzero
  refine ⟨c,?_,fun i => hb (.inl i),⟨-pack b,?_⟩⟩
  · by_contra! h
    simp only [h,map_zero,zero_mul,sum_const_zero,zero_add] at heq
    have hz := (mul_eq_zero.mp heq).resolve_right hR
    obtain ⟨i|i,hi⟩ := hne
    · exact hi (h i)
    have := pack_coeff b i
    rw [hz,coeff_zero] at this
    exact hi this.symm
  rw [eq_neg_of_add_eq_zero_left heq]
  ring

lemma Width.dy {R : BiPoly K} (h : Width R e) : Width (derivative R) e := by
  intro j
  rw [coeff_derivative,show (j:K[X]) + 1 = C ((j:K) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h _)

/-- A short nonzero polynomial c(X) in the ideal (R, ∂R/∂Y). -/
theorem short_discriminant (R : BiPoly K) [CharZero K] (hir : Irreducible R)
    (hk : R.natDegree = k) (hk0 : 0 < k) (he : Width R e) :
    ∃ c : K[X], c ≠ 0 ∧ c.natDegree ≤ (2*k+1)*e ∧
      ∃ V : BiPoly K, R ∣ C c + V * derivative R := by
  let P : Fin (k+1) → BiPoly K := Fin.cons 1 (fun j : Fin k => X^(j:ℕ) * derivative R)
  have hy : ∀ i, (P i).natDegree ≤ 2*k := by
    intro i
    cases i using Fin.cases with
    | zero => simp [P]
    | succ j =>
      simp only [P,Fin.cons_succ]
      exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := natDegree_derivative_le R; omega)
  have hx : ∀ i, Width (P i) e := by
    intro i
    cases i using Fin.cases with
    | zero =>
      intro j
      simp only [P,Fin.cons_zero,coeff_one]
      split <;> simp
    | succ j => simpa only [P,Fin.cons_succ] using he.dy.shift j
  obtain ⟨a,hne,ha,hdiv⟩ := mod_relation R hir.ne_zero hk he P (by omega : k ≤ 2*k) hy hx
  let b := fun j : Fin k => a j.succ
  have hv : R ∣ C (a 0) + pack b * derivative R := by
    rw [Fin.sum_univ_succ] at hdiv
    simpa only [P,Fin.cons_zero,Fin.cons_succ,mul_one,pack,b,← C_mul_X_pow_eq_monomial,
      sum_mul,mul_assoc] using hdiv
  refine ⟨a 0,?_,ha 0,pack b,hv⟩
  intro ha0
  rw [ha0,map_zero,zero_add] at hv
  have hd : derivative R ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h; omega
  have hv' := (hir.prime.dvd_or_dvd hv).resolve_right (fun h => by
    have := natDegree_le_of_dvd h hd
    have := natDegree_derivative_le R
    omega)
  have hb : pack b = 0 := by
    by_contra hb
    have hdeg : (pack b).natDegree ≤ k-1 := by
      unfold pack
      exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (by omega)
    have := natDegree_le_of_dvd hv' hb
    omega
  obtain ⟨i,hi⟩ := hne
  cases i using Fin.cases with
  | zero => exact hi ha0
  | succ j =>
    have := pack_coeff b j
    rw [hb,coeff_zero] at this
    exact hi this.symm

end
end Astra.Sparse
#print axioms Astra.Sparse.short_discriminant
