import Renyi.MReference

/-! # Domination on a selected set of observed prefixes -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val seqLaw first)
noncomputable section

lemma Code.compare {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {T : Ω → Ω} (C : Code T) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Y} [IsProbabilityMeasure Q] {K : ℝ}
    {E : Set Ω} {F : Set Y} {g : Y → ℝ} (n : ℕ)
    (hK : 0 ≤ K) (hF : MeasurableSet F) (hg : Measurable g)
    (h : ∀ x ∈ E, C.mass P n (C.read n x) ≤ K * Q.real {y | y ∈ F ∧ g y = C.read n x}) :
    P.real E ≤ K * Q.real F := by
  let S := (C.pool n).filter fun z => ∃ x ∈ E, C.read n x = z
  let H := fun z => {y | y ∈ F ∧ g y = z}
  have hp : E ⊆ ⋃ z ∈ S, {x | C.read n x = z} :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr ⟨C.mem n x,x,hx,rfl⟩,rfl⟩
  refine (measureReal_mono hp (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine le_trans (b := ∑ z ∈ S, K * Q.real (H z)) ?_ ?_
  · apply sum_le_sum
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hz).2
    exact h x hx
  have hi : Pairwise (Function.onFun Disjoint H) := by
    intro z w h
    exact Set.disjoint_left.mpr (fun y hz hw => h (hz.2.symm.trans hw.2))
  have hm (z) : MeasurableSet (H z) := hF.inter (hg (measurableSet_singleton z))
  rw [← mul_sum,← measureReal_biUnion_finset (hi.set_pairwise _) (fun z _ => hm z)]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hK
  exact Set.iUnion₂_subset fun z _ _ hy => hy.1

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {m : ℕ} {l : ℝ} (C : Grouping A l m)
    {R : Law (Word α m)} (hr : R.Full)

lemma project_compare {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω}
    (D : Code T) {P : Measure Ω} [IsProbabilityMeasure P] {K : ℝ}
    {E : Set Ω} {F : Set ℝ} (k : ℕ) (hK : 0 ≤ K) (hF : MeasurableSet F)
    (h : ∀ x ∈ E, ∃ w : Word (Word α m) k, readWord C k w = D.read (m*k) x ∧
      D.mass P (m*k) (D.read (m*k) x) ≤ K * (R.iid (Fin k)).w w ∧
      ∀ y, first k y = w → draw C y ∈ F) :
    P.real E ≤ K * (reference C hr).real F := by
  let B := Low.reweight C hr
  have he : (reference C hr).real F = (seqLaw B).real (draw C ⁻¹' F) := by
    rw [measureReal_def,reference,Measure.map_apply (measurable_draw C) hF]; rfl
  rw [he]
  refine D.compare (m*k) hK ((measurable_draw C) hF)
    ((measurable_of_countable (readWord C k)).comp (Many.measurable_first k)) ?_
  intro x hx
  obtain ⟨w,hw,hu,hy⟩ := h x hx
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hw' : (R.iid (Fin k)).w w = (seqLaw B).real (first k ⁻¹' {w}) := by
    change (Many.letters B k).wt w = _
    rw [← Many.first_wt,measureReal_def,Measure.map_apply
      (Many.measurable_first _) (measurableSet_singleton _)]
    rfl
  rw [hw']
  refine measureReal_mono ?_
  intro y h'
  change first k y = w at h'
  exact ⟨hy _ h',(congrArg (readWord C k) h').trans hw⟩

end
end Astra.Stationary
