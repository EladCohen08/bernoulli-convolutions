import Renyi.Normalize

/-! # Recoding and zero-weight letters -/
open MeasureTheory Finset Real Filter Topology
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
    [Fintype α] [Fintype γ] [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    {p : Measure α} [IsProbabilityMeasure p] {σ : Measure γ} [IsProbabilityMeasure σ]
    {f : γ → α} (hf : σ.map f = p) (d : α → ℝ) (l : ℝ)

include hf in
theorem distribution_map : distribution p d l = distribution σ (d ∘ f) l := by
  have hm : Measurable f := measurable_of_countable _
  have ha : Measurable (fun ω : ℕ → α => ∑' i, l^i * d (ω i)) :=
    Measurable.tsum fun i => (measurable_of_countable (fun b : α => l^i * d b)).comp
      (measurable_pi_apply i)
  have he := Measure.infinitePi_map_pi (fun _ : ℕ => σ) (f := fun _ => f) (fun _ => hm)
  simp only [hf] at he
  have hm' : Measurable (fun x : ℕ → γ => fun i => f (x i)) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  rw [distribution,← he,Measure.map_map ha hm']
  rfl

lemma expectation (p : Measure α) [IsProbabilityMeasure p] (n : ℕ)
    (g : (Fin n → α) → ℝ) :
    ∑ w, weight p w * g w =
      ∫ w, g w ∂Measure.infinitePi (fun _ : Fin n => p) := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [weight,Measure.infinitePi_eq_pi,measureReal_def,Measure.pi_singleton,
    ENNReal.toReal_prod,smul_eq_mul]

include hf in
lemma expect_map (n : ℕ) (g : (Fin n → α) → ℝ) :
    ∑ w, weight p w * g w = ∑ v : Fin n → γ, weight σ v * g (f ∘ v) := by
  have hm : Measurable f := measurable_of_countable _
  have he := Measure.infinitePi_map_pi (fun _ : Fin n => σ) (f := fun _ => f) (fun _ => hm)
  simp only [hf] at he
  rw [expectation,expectation,← he,integral_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  rfl

include hf in
lemma atom_map {n : ℕ} (u : Fin n → α) : atom p d l u =
    ∑ v : Fin n → γ, if value (d ∘ f) l v = value d l u then weight σ v else 0 := by
  have he := expect_map hf n (fun w => if value d l w = value d l u then 1 else 0)
  unfold atom
  have mul_flag (x : ℝ) (b : Prop) [Decidable b] :
      (if b then x else 0) = x * (if b then (1:ℝ) else 0) := by split <;> simp
  convert he using 1 <;> apply sum_congr rfl <;> intro v _ <;> exact mul_flag _ _

include hf in
lemma block_map (q : ℝ) (n : ℕ) : blockEntropy p d l q n = blockEntropy σ (d ∘ f) l q n := by
  unfold blockEntropy
  rw [expect_map hf n (fun w => atom p d l w ^ (q-1))]
  simp only [atom_map hf]
  rfl

omit [MeasurableSingletonClass α] in
lemma atom_nonneg (p : Measure α) {n : ℕ} (u : Fin n → α) : 0 ≤ atom p d l u :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => measureReal_nonneg) le_rfl

include hf in
lemma largest_map (n : ℕ) : largestAtom p d l n = largestAtom σ (d ∘ f) l n := by
  have ha : Nonempty α := nonempty_of_isProbabilityMeasure p
  have hb : Nonempty γ := nonempty_of_isProbabilityMeasure σ
  refine le_antisymm (ciSup_le fun u => ?_) (ciSup_le fun v => ?_)
  · rw [atom_map hf]
    by_cases h : ∃ v : Fin n → γ, value (d ∘ f) l v = value d l u
    · obtain ⟨v,hv⟩ := h
      rw [← hv]
      exact le_ciSup (Set.finite_range (atom σ (d ∘ f) l (n := n))).bddAbove v
    push Not at h
    simp only [ite_eq_right (h _),sum_const_zero]
    obtain ⟨v⟩ := (inferInstance : Nonempty (Fin n → γ))
    exact (atom_nonneg (d ∘ f) l σ v).trans (le_ciSup (Set.finite_range _).bddAbove v)
  have hh := le_ciSup (Set.finite_range (atom p d l (n := n))).bddAbove (f ∘ v)
  rwa [atom_map hf] at hh

lemma support_law (p : Measure α) [IsProbabilityMeasure p] :
    ∃ σ : Measure {i // 0 < p.real {i}}, IsProbabilityMeasure σ ∧
      (∀ i, 0 < σ.real {i}) ∧ σ.map Subtype.val = p := by
  let S := {i | 0 < p.real {i}}
  have hm := MeasurableEmbedding.subtype_coe (show MeasurableSet S from Set.to_countable S |>.measurableSet)
  let σ := p.comap (fun i : S => i.val)
  have he : σ.map Subtype.val = p := by
    apply Measure.ext
    intro t ht
    rw [Measure.map_apply hm.measurable ht,hm.comap_apply]
    apply Filter.EventuallyEqSet.measure_eq
    apply ae_iff_of_countable.mpr
    intro i hi
    have hi' : i ∈ S := ENNReal.toReal_pos hi (measure_ne_top _ _)
    change i ∈ (Subtype.val : S → α) '' (Subtype.val ⁻¹' t) ↔ i ∈ t
    exact ⟨by rintro ⟨j,hj,rfl⟩; exact hj,fun h => ⟨⟨i,hi'⟩,h,rfl⟩⟩
  have : IsProbabilityMeasure (σ.map Subtype.val) := by rw [he]; infer_instance
  refine ⟨σ,Measure.isProbabilityMeasure_of_map hm.measurable.aemeasurable,fun i => ?_,he⟩
  rw [measureReal_def,hm.comap_apply,Set.image_singleton]
  exact i.property

end
end Astra.RandomSeries
