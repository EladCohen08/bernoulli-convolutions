import Renyi.NPath

/-! # Exact moment dimensions for positive ratios and real finite observations -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l q b c D : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Ω → ℝ} {m : ℕ}

omit [IsProbabilityMeasure P] in
lemma Path.affine_cut (U : Path T l α) (ha : ∀ x, d x = c+b*U.A.d (U.f x)) (hb : 0 < b)
    (h : CutBound P T d l m D) :
    U.code.Decoupled P m D := by
  intro n z w
  have hh := h n ((∑ i ∈ Finset.range m, l^i*c)+b*z) ((∑ i ∈ Finset.range n, l^i*c)+b*w)
  simp only [U.affine_observation ha,add_right_inj,mul_right_inj' hb.ne'] at hh
  exact hh

lemma Path.affine_R (U : Path T l α) (P : Measure Ω) [IsProbabilityMeasure P]
    (ha : ∀ x, d x = c+b*U.A.d (U.f x)) (hb : 0 < b) (hq : 1 < q) :
    blockEntropy P T d l q = U.code.R P q := by
  funext n
  rw [Code.R,Code.Z,Table.energy_eq _ _ hq]
  simp only [blockEntropy,U.affine_observation ha,add_right_inj,mul_right_inj' hb.ne']
  rfl

theorem positive_moments (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : 0 < l) (hu : l < 1)
    (hc : LightCuts P T d l) (hq : 1 < q) :
    DimensionFormula P T d l q := by
  obtain ⟨D,hD,hk,he⟩ := hc
  refine normalize ht hd hf hl hu ?_
  intro S _ U b c hb ha
  obtain ⟨hr,hh⟩ := U.dimension hq hD (fun m => U.affine_cut ha hb (hk m)) he
  have h := U.affine_R P ha hb hq
  have hm : distribution P T d l =
      (U.image P).map (fun z => (∑' i : ℕ, l^i*c)+b*z) := by
    rw [Path.image,Measure.map_map (by fun_prop) U.measurable_project]
    exact congrArg (fun f => P.map f) (funext (U.affine_project ha))
  unfold DimensionFormula rate
  rw [h,abs_of_pos hl,hm]
  exact ⟨hr,(dimension_iff _ hq).mp (affine_dimension _ hb hq hh)⟩

end
end Astra.Stationary
