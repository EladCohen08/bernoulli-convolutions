import Renyi.PointMass

/-! # The dimension formula for finite random series

See Renyi.Statement for every definition in the two main statements.
Zero weights, repeated digit values, signed ratios and exact overlaps are allowed.
-/
open MeasureTheory Finset Real Filter Topology
open scoped Classical
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l q : ℝ}

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSpace α] in
lemma constant_or_values : (∃ c, ∀ i, d i = c) ∨ (∃ i j, d i < d j) := by
  by_cases a : ∃ i j, d i < d j
  · exact Or.inr a
  push Not at a
  by_cases h : Nonempty α
  · obtain ⟨i⟩ := h
    exact Or.inl ⟨d i,fun j => le_antisymm (a i j) (a j i)⟩
  exact Or.inl ⟨0,fun i => (h ⟨i⟩).elim⟩

lemma both_of_positive (hp : ∀ i, 0 < p.real {i})
    (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q) :
    DimensionFormula p d l q ∧ MaxDimensionFormula p d l := by
  rcases constant_or_values d with ⟨c,h⟩|h
  · exact constant_formula p l h q
  obtain ⟨C⟩ := Many.normalize p d hp h
  exact ⟨formula_of_coordinates C hl hu hq,max_of_coordinates C hl hu⟩

theorem both (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q) :
    DimensionFormula p d l q ∧ MaxDimensionFormula p d l := by
  obtain ⟨σ,hs,hp,hf⟩ := support_law p
  unfold DimensionFormula MaxDimensionFormula rate minRate
  simp only [block_map hf,largest_map hf,distribution_map hf]
  exact both_of_positive σ _ hp hl hu hq

/-- The exact Rényi entropy rate and the metric Lq dimension both exist.
The latter is the smaller of 1 and the former divided by log (1/|l|). -/
theorem dimension (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q) :
    DimensionFormula p d l q :=
  (both p d hl hu hq).1

/-- Largest-interval version. The centers may be anywhere in ℝ. -/
theorem max_dimension (hl : l ≠ 0) (hu : |l| < 1) :
    MaxDimensionFormula p d l :=
  (both p d hl hu (show (1:ℝ) < 2 by norm_num)).2

omit [MeasurableSingletonClass α] [IsProbabilityMeasure p] in
theorem distinct_rate (hi : ∀ n, Function.Injective (value d l (n := n))) (hq : 1 < q) :
    rate p d l q = -log (∑ i, p.real {i} ^ q) / (q-1) := by
  have ha {n : ℕ} (w : Fin n → α) : atom p d l w = weight p w := by
    simp [atom,(hi n).eq_iff]
  have hz (n : ℕ) : (∑ w : Fin n → α, weight p w * atom p d l w ^ (q-1)) =
      (∑ i, p.real {i} ^ q)^n := by
    calc
      _ = ∑ w : Fin n → α, ∏ i, p.real {w i} ^ q := by
        apply sum_congr rfl
        intro w _
        rw [ha,← Orders.power_step (show 0 ≤ weight p w from
          prod_nonneg fun _ _ => measureReal_nonneg) hq,weight]
        exact (Real.finsetProd_rpow univ (fun i => p.real {w i}) (fun _ _ => measureReal_nonneg) q).symm
      _ = ∏ _ : Fin n, ∑ i, p.real {i} ^ q :=
        (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ i => p.real {i} ^ q)).symm
      _ = _ := by simp
  have he (n : ℕ) : blockEntropy p d l q (n+1) / ((n:ℝ)+1) =
      -log (∑ i, p.real {i} ^ q) / (q-1) := by
    rw [blockEntropy,hz,log_pow,Nat.cast_succ,neg_mul_eq_mul_neg,
      mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]
  simp only [rate,he,ciInf_const]

/-- For distinct words at each length, only the single-letter probabilities
enter the numerator. There is no separation-rate condition. -/
theorem distinct_dimension (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q)
    (hi : ∀ n, Function.Injective (value d l (n := n))) :
    HasDimension (distribution p d l) q
      (min 1 (-log (∑ i, p.real {i} ^ q) / (q-1) / log |l|⁻¹)) := by
  rw [← distinct_rate p d hi hq]
  exact (dimension p d hl hu hq).2

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.dimension
#print axioms Astra.RandomSeries.max_dimension
#print axioms Astra.RandomSeries.distinct_dimension
