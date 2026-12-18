import Many.Approximation

/-! # Public finite-size entropy bounds without a Mahler gap -/
open Real MeasureTheory IntermediateField NumberField
namespace Astra.Many
noncomputable section
variable {α : Type} [Fintype α] {lam : ℝ}

theorem approximation (A : Alphabet α) (hl : 0 < lam) (hu : lam < 1)
    (ha : IsAlgebraic ℚ lam) (hd : ∀ i, IsAlgebraic ℚ (A.d i)) :
    ∃ (E : ℝ) (s : ℕ), ∀ m : ℕ, 0 < m →
      entropy A lam m - (E + s * log m) ≤ m * rate A lam ∧
      m * rate A lam ≤ entropy A lam m := by
  let S := insert lam (Set.range A.d)
  let L := IntermediateField.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range A.d).insert lam
  have hfin : Finite S := hS
  have hL : FiniteDimensional ℚ L := finiteDimensional_adjoin (by
    rintro x (rfl|⟨i,rfl⟩)
    · exact ha.isIntegral
    · exact (hd i).isIntegral)
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let x : L := ⟨lam,subset_adjoin ℚ S (Set.mem_insert _ _)⟩
  let d : α → L := fun i => ⟨A.d i,subset_adjoin ℚ S (.inr ⟨i,rfl⟩)⟩
  obtain ⟨E,hE⟩ := approximation_field A L x d (fun _ => rfl) hl hu
  exact ⟨E,Gaps.unitCount x,hE⟩

theorem finite_bounds [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)
    (hl : 0 < lam) (hu : lam < 1) (ha : IsAlgebraic ℚ lam)
    (hd : ∀ i j k, d k ≠ d j → IsAlgebraic ℚ ((d i-d j)/(d k-d j))) :
    ∃ (E : ℝ) (s : ℕ), ∀ m : ℕ, 0 < m →
      blockEntropy μ d lam m - (E + s * log m) ≤ m * entropyRate μ d lam ∧
      m * entropyRate μ d lam ≤ blockEntropy μ d lam m := by
  obtain ⟨C⟩ := normalize μ d hw hne
  simp only [C.entropy_eq,C.rate_eq]
  apply approximation C.A hl hu ha
  intro i
  rw [C.normalized]
  refine hd _ _ _ ?_
  rw [C.digits,C.digits,C.A.one,C.A.zero]
  linarith [C.pos]

end
end Astra.Many
#print axioms Astra.Many.finite_bounds
