import Astra.SparseODE

/-! # A bound on the number of separated groups of terms

Each coefficient following a long gap gives a distinct root of the
same nonzero polynomial of degree at most the order of the equation.
-/
open Polynomial Finset
namespace Astra.Sparse
noncomputable section
variable {K : Type*} [Field K] {n k D : ℕ} {f : K[X]}

def starts (T : Finset ℕ) (n D : ℕ) :=
  T.filter fun r => r + 2*D < n ∧ ∀ j ∈ T, j < r → j + D < r

lemma iter_coeff (f : K[X]) (i j : ℕ) :
    (theta^[i] f).coeff j = f.coeff j * (j:K)^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',theta_coeff,ih,pow_succ,mul_assoc]

lemma first_term {r u : ℕ} (hgap : ∀ j ∈ f.support, j < r → j+D < r)
    (p : K[X]) (hp : p.natDegree ≤ D) (hu : ∀ i < u, p.coeff i = 0) (i : ℕ) :
    (p * theta^[i] f).coeff (u+r) = p.coeff u * (f.coeff r * (r:K)^i) := by
  rw [coeff_mul, sum_eq_single_of_mem (u,r) (by simp)]
  · rw [iter_coeff]
  rintro ⟨a,b⟩ hab hne
  have he : a+b = u+r := mem_antidiagonal.mp hab
  simp only [iter_coeff]
  rcases lt_trichotomy a u with h | rfl | h
  · rw [hu a h,zero_mul]
  · exact (hne (Prod.ext rfl (by dsimp; omega))).elim
  by_cases hb : b ∈ f.support
  · have := hgap b hb (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a),zero_mul]
  rw [notMem_support_iff.mp hb,zero_mul,mul_zero]

theorem starts_le [CharZero K] (a : Fin (k+1) → K[X])
    (hne : ∃ i, a i ≠ 0) (hd : ∀ i, (a i).natDegree ≤ D)
    (h : X^(n-D) ∣ ∑ i, a i * (theta^[(i:ℕ)] f)) :
    (starts f.support n D).card ≤ k := by
  classical
  have hex : ∃ u : ℕ, ∃ i, (a i).coeff u ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨_,i,leadingCoeff_ne_zero.mpr hi⟩
  let u := Nat.find hex
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  have hu : u ≤ D := (le_natDegree_of_ne_zero hi).trans (hd i)
  have hlow (j) : ∀ l < u, (a j).coeff l = 0 := fun l hl => by
    by_contra hne'
    exact Nat.find_min hex hl ⟨j,hne'⟩
  let I := pack fun j => (a j).coeff u
  have hI : I ≠ 0 := by
    intro hz
    have hh : I.coeff i = (a i).coeff u := pack_coeff _ _
    rw [hz,coeff_zero] at hh
    exact hi hh.symm
  have hdeg : I.natDegree ≤ k := by
    unfold I pack
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  refine (card_le_card_of_injOn (fun r : ℕ => (r:K)) (t := I.roots.toFinset)
    ?_ (Nat.cast_injective (R := K)).injOn).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))
  intro r hr
  obtain ⟨hr,hbound,hg⟩ := mem_filter.mp hr
  have hz := X_pow_dvd_iff.mp h (u+r) (by omega)
  rw [finsetSum_coeff] at hz
  simp_rw [show ∀ j : Fin (k+1), (a j * theta^[j.val] f).coeff (u+r) =
    (a j).coeff u * (f.coeff r * (r:K)^j.val) from
      fun j => first_term hg _ (hd j) (hlow j) _] at hz
  rw [SetLike.mem_coe,Multiset.mem_toFinset,mem_roots hI,IsRoot.def]
  apply mul_left_cancel₀ (mem_support_iff.mp hr)
  rw [mul_zero]
  unfold I pack
  rw [eval_finsetSum,mul_sum]
  refine Eq.trans (sum_congr rfl ?_) hz
  intro j _
  rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
  ring

end
end Astra.Sparse
#print axioms Astra.Sparse.starts_le
