import Astra.Fourier.Siegel

/-! # A small kernel vector over a polynomial ring

Eliminate one more column than rows by comparing dimensions over K.
A rectangular array of bounded-degree polynomials has a relation of
degree at most the number of rows times the entry degree. No estimates
for determinants or heights are needed here.
-/
open Polynomial Finset
namespace Astra.Sparse
noncomputable section
open Astra.Fourier

variable {K : Type*} [Semiring K] {ι : Type*} [Fintype ι]

def pack {s : ℕ} (u : Fin s → K) : K[X] :=
  ∑ j : Fin s, monomial (j:ℕ) (u j)

lemma pack_coeff {s : ℕ} (u : Fin s → K) (j : Fin s) :
    (pack u).coeff j = u j := by
  simp [pack, coeff_monomial, Finsupp.single_apply,← Fin.ext_iff]

section
variable {L : Type*} [Field L]
theorem short_relation (P : ι → BiPoly L) {d e : ℕ} (hcard : d+1 < Fintype.card ι)
    (hy : ∀ i, (P i).natDegree ≤ d) (hx : ∀ i j, ((P i).coeff j).natDegree ≤ e) :
    ∃ a : ι → L[X], (∃ i, a i ≠ 0) ∧ (∀ i, (a i).natDegree ≤ (d+1)*e) ∧
      ∑ i, C (a i) * P i = 0 := by
  let s := (d+1) * e + 1
  let v : ι × Fin s → (Fin (d+1) × Fin (s+e)) → L :=
    fun u t => (X ^ (u.2:ℕ) * (P u.1).coeff t.1).coeff t.2
  have hnot : ¬ LinearIndependent L v := by
    intro h
    have hb := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hb
    have hlt : (d+1)*(s+e) < (d+1+1)*s := by unfold s; nlinarith
    exact hlt.not_ge ((Nat.mul_le_mul_right _ hcard).trans hb)
  obtain ⟨g,hg,⟨⟨i,j⟩,hij⟩⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let a := fun i => pack (fun j => g (i,j))
  have hd (i) : (a i).natDegree ≤ (d+1)*e := by
    unfold a pack
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  refine ⟨a,⟨i,fun h => hij ?_⟩,hd,?_⟩
  · have := pack_coeff (fun j => g (i,j)) j
    change (a i).coeff j = _ at this
    rwa [h,coeff_zero,eq_comm] at this
  have hdeg : (∑ i, C (a i) * P i).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hy i)
  ext r m
  rw [coeff_zero,coeff_zero]
  by_cases hr : d < r
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hr),coeff_zero]
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  by_cases hm : m < s + e
  · have H := congrFun hg ((⟨r,by omega⟩,⟨m,hm⟩) : Fin (d+1) × Fin (s+e))
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,Pi.zero_apply] at H
    simp only [a,pack,sum_mul,finsetSum_coeff,← C_mul_X_pow_eq_monomial,
      mul_assoc,coeff_C_mul]
    exact H
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := (d+1)*e+e) fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hd i) (hx i r))) (by unfold s at hm; omega)

end
end
end Astra.Sparse
#print axioms Astra.Sparse.short_relation
