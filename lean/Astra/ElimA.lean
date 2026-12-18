import Astra.Fourier.FiniteHeight

/-!
# Resultant height bound and the common-factor step (§4 (5), §5)
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma HtLe.units_smul {p : K[X]} {Λ : ℝ} (h : HtLe p Λ) (s : ℤˣ) : HtLe (s • p) Λ := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h
  · simpa using h.neg

lemma natDegree_units_smul_le (p : K[X]) (s : ℤˣ) : (s • p).natDegree ≤ p.natDegree := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp

lemma HtLe.prod {ι : Type*} (s : Finset ι) (f : ι → K[X]) {Λ : ℝ} {n : ℕ}
    (h : ∀ i ∈ s, HtLe (f i) Λ) (hd : ∀ i ∈ s, (f i).natDegree ≤ n) :
    HtLe (∏ i ∈ s, f i) (s.card * (Λ + Module.finrank ℚ K * log (n + 1))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HtLe.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    refine (h1.mul (hd a (Finset.mem_insert_self a s)) h2).mono (le_of_eq ?_)
    push_cast; ring

variable {P Q : BiPoly K} {Λ : ℝ} {n : ℕ}

lemma sylvester_entry (hΛ : 0 ≤ Λ) (hP : ∀ j, HtLe (P.coeff j) Λ) (hQ : ∀ j, HtLe (Q.coeff j) Λ)
    (hPn : ∀ j, (P.coeff j).natDegree ≤ n) (hQn : ∀ j, (Q.coeff j).natDegree ≤ n)
    (m k : ℕ) (i j : Fin (m + k)) :
    HtLe (sylvester P Q m k i j) Λ ∧ (sylvester P Q m k i j).natDegree ≤ n := by
  have h0 : HtLe (0 : K[X]) Λ ∧ (0 : K[X]).natDegree ≤ n := ⟨HtLe.zero.mono hΛ, by simp⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact ⟨hQ _, hQn _⟩
    · exact h0
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact ⟨hP _, hPn _⟩
    · exact h0

/-- Height and degree of the resultant, with explicit sizes `m`, `k`. -/
theorem resultant_htLe_aux (hΛ : 0 ≤ Λ) (hP : ∀ j, HtLe (P.coeff j) Λ)
    (hQ : ∀ j, HtLe (Q.coeff j) Λ)
    (hPn : ∀ j, (P.coeff j).natDegree ≤ n) (hQn : ∀ j, (Q.coeff j).natDegree ≤ n) (m k : ℕ) :
    HtLe (resultant P Q m k) ((m + k).factorial * ((m + k) * (Λ + Module.finrank ℚ K *
      log (n + 1)) + Module.finrank ℚ K * log 2)) ∧
    (resultant P Q m k).natDegree ≤ (m + k) * n := by
  have he := sylvester_entry hΛ hP hQ hPn hQn m k
  rw [resultant, Matrix.det_apply]
  constructor
  · have h := HtLe.sum (Finset.univ : Finset (Equiv.Perm (Fin (m + k))))
      (fun σ => Equiv.Perm.sign σ • ∏ i, sylvester P Q m k (σ i) i)
      (fun _ => (m + k : ℕ) * (Λ + Module.finrank ℚ K * log (n + 1)))
      (fun σ _ => by
        refine HtLe.units_smul ?_ _
        have := HtLe.prod (Finset.univ : Finset (Fin (m + k)))
          (fun i => sylvester P Q m k (σ i) i) (n := n) (fun i _ => (he _ _).1)
          (fun i _ => (he _ _).2)
        simpa using this)
    refine h.mono (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
    refine (natDegree_units_smul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ n (fun i _ => (he _ _).2)).trans ?_
    simp

end Astra.Fourier
