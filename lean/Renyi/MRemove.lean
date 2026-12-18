import Renyi.MShift

/-! # Discarding a sparse set of exceptions along a stationary trajectory -/
open Real MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} {B : ℕ → Set Ω} {δ : ℝ}

lemma rare_limit (hm : ∀ n, MeasurableSet (B n))
    (h : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∉ B n) :
    Tendsto (fun n => P.real (B n)) atTop (𝓝 0) := by
  let D := fun n => ⋃ i ≥ n, B i
  have hd (n) : MeasurableSet (D n) := MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => hm i
  have ha : Antitone D := by
    intro m n hmn x hx
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,hmn.trans hi,he⟩
  have hz : P (⋂ n, D n) = 0 := by
    refine measure_mono_null (t := {x | ¬ ∀ᶠ n in atTop, x ∉ B n}) ?_ (ae_iff.mp h)
    intro x hx he
    obtain ⟨n,hn⟩ := eventually_atTop.mp he
    obtain ⟨i,hi,he'⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n)
    exact hn i hi he'
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hd n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) he
  exact measureReal_mono (show B n ⊆ D n from fun x hx => Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)
    (measure_ne_top _ _)

lemma ae_of_small_errors {G : Ω → Prop} {δ : ℝ} (hd : 0 < δ)
    (hB : ∀ n, MeasurableSet (B n)) (hrare : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∉ B n)
    {k : ℕ → ℕ} (hT : MeasurePreserving T P P)
    (h : ∀ᶠ m in atTop, ∀ᵐ x ∂P, (∀ n : ℕ, visits (T^[k m]) (B m) n x ≤ n*δ) → G x) :
    ∀ᵐ x ∂P, G x := by
  have ht := (rare_limit hB hrare).div_const δ
  rw [zero_div] at ht
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [h] with m hm
  refine le_trans ?_ (maximal_visits (hT.iterate (k m)) (hB m) hd)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm] with x hx he
  change ¬ G x at he
  exact not_forall.mp (mt hx he) |>.imp fun n hn => lt_of_not_ge hn

lemma sparse_visits {G : Ω → Prop} (hd : 0 < δ) (hT : MeasurePreserving T P P)
    (hA : MeasurableSet A) (hi : ∀ᵐ x ∂P, x ∈ A → ∀ m : ℕ, T^[m] x ∈ A)
    (hB : ∀ n, MeasurableSet (B n))
    (hrare : ∀ᵐ x ∂P, x ∈ A → ∀ᶠ m in atTop, x ∉ B m)
    (k : ℕ → ℕ)
    (h : ∀ᶠ m in atTop, ∀ᵐ x ∂P, x ∈ A → (∀ n : ℕ, visits (T^[k m]) (B m) n x ≤ n*δ) → G x) :
    ∀ᵐ x ∂P, x ∈ A → G x := by
  refine ae_of_small_errors hd (B := fun m => A ∩ B m)
    (fun n => hA.inter (hB n)) ?_ (k := k) hT ?_
  · filter_upwards [hrare] with x hx
    by_cases he : x ∈ A
    · filter_upwards [hx he] with m hm
      exact fun ht => hm ht.2
    exact Eventually.of_forall fun _ h' => he h'.1
  filter_upwards [h] with m hm
  filter_upwards [hm,hi] with x hx hx' hv he
  refine hx he fun n => ?_
  apply le_trans _ (hv n)
  refine Finset.sum_le_sum fun i _ => ?_
  have hy : (T^[k m])^[i] x ∈ A := by rw [← Function.iterate_mul]; exact hx' he _
  by_cases h' : (T^[k m])^[i] x ∈ B m <;> simp [h',hy]

end
end Astra.Stationary
