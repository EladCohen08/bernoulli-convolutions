import Renyi.Recode

/-! # Degenerate alphabets and point masses -/
open MeasureTheory Finset Real Filter Topology Metric
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (l : ℝ) {d : α → ℝ} {c : ℝ} (hd : ∀ i, d i = c)

lemma weights_one (n : ℕ) : ∑ w : Fin n → α, weight p w = 1 := by
  change ∑ w : Fin n → α, ∏ i, p.real {w i} = 1
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i : α => p.real {i})]
  simp only [sum_measureReal_singleton,coe_univ,probReal_univ,prod_const_one]

include hd in
lemma constant_atom {n : ℕ} (w : Fin n → α) : atom p d l w = 1 := by
  simp only [atom,value,hd,↓reduceIte,weights_one]

omit [Fintype α] [MeasurableSingletonClass α] in
include hd in
lemma constant_distribution : distribution p d l = Measure.dirac (∑' i : ℕ, l^i * c) := by
  simp only [distribution,hd,Measure.map_const,measure_univ,one_smul]

theorem dirac_dimension {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (z : X) (q : ℝ) : HasDimension (Measure.dirac z) q 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < r := hr
  rw [integral_dirac,measureReal_def,Measure.dirac_apply_of_mem (mem_closedBall_self h.le)]
  simp

theorem dirac_max {X : Type} [MetricSpace X] [MeasurableSpace X] (z : X) :
    HasMaxDimension (Measure.dirac z) 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < r := hr
  have : Nonempty X := ⟨z⟩
  have e : (⨆ x, (Measure.dirac z).real (closedBall x r)) = 1 := by
    refine le_antisymm (ciSup_le fun x => measureReal_le_one) (le_ciSup_of_le
      (f := fun x => (Measure.dirac z).real (closedBall x r)) ⟨1,?_⟩ z ?_)
    · rintro _ ⟨_,rfl⟩
      exact measureReal_le_one
    rw [measureReal_def,Measure.dirac_apply_of_mem (mem_closedBall_self h.le)]
    simp
  simp [e]

include hd in
theorem constant_formula (q : ℝ) : DimensionFormula p d l q ∧ MaxDimensionFormula p d l := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure p
  have hb (n : ℕ) : blockEntropy p d l q n = 0 := by
    simp only [blockEntropy,constant_atom p l hd,one_rpow,mul_one,weights_one,log_one,neg_zero,
      zero_div]
  have hm (n : ℕ) : largestAtom p d l n = 1 := by
    simp only [largestAtom,constant_atom p l hd,ciSup_const]
  simp only [DimensionFormula,MaxDimensionFormula,rate,minRate,hm,hb,zero_div,log_one,neg_zero,
    ciInf_const,min_eq_right zero_le_one,constant_distribution p l hd]
  exact ⟨⟨tendsto_const_nhds,dirac_dimension _ _⟩,tendsto_const_nhds,dirac_max _⟩

end
end Astra.RandomSeries
