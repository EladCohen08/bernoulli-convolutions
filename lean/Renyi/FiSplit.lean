import Renyi.RVInterval

/-! # Independence and mass of the exact prefix and the infinite continuation -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

open ProbabilityTheory

def read (A : Alphabet α) (l : ℝ) (n : ℕ) (ω : ℕ → α) := val A n l (first n ω)

def rest (A : Alphabet α) (l : ℝ) (n : ℕ) (ω : ℕ → α) := Many.series A l (fun i => ω (i+n))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma read_mem (A : Alphabet α) (l : ℝ) (n : ℕ) (ω : ℕ → α) :
    read A l n ω ∈ atoms A l n := mem_image_of_mem _ (mem_univ _)

lemma rest_map (A : Alphabet α) (l : ℝ) (n : ℕ) :
    (seqLaw A).map (rest A l n) = law A l := by
  have h : (seqLaw A).map (fun (ω : ℕ → α) i => ω (i+n)) = seqLaw A :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => letterLaw A)
      (show Function.Injective (fun i : ℕ => i+n) from fun _ _ e => Nat.add_right_cancel e)
  rw [← show Many.series A l ∘ (fun (ω : ℕ → α) i => ω (i+n)) = rest A l n by rfl,
    ← Measure.map_map (Many.measurable_series A l) (by fun_prop),h]
  rfl

lemma independent (A : Alphabet α) (l : ℝ) (n : ℕ) :
    IndepFun (read A l n) (rest A l n) (seqLaw A) := by
  let S := Set.Iio n
  let T := Set.Ici n
  have hd : Disjoint S T := Set.disjoint_left.mpr fun i hs ht => (not_lt.mpr (show n ≤ i from ht)) hs
  have hi : iIndepFun (fun i (ω : ℕ → α) => ω i) (seqLaw A) :=
    iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)
  let f := fun η : S → α => val A n l (fun i => η ⟨i.val,i.isLt⟩)
  let g := fun η : T → α => Many.series A l (fun i => η ⟨i+n,Nat.le_add_left n i⟩)
  have hf : Measurable f :=
    (measurable_of_countable (val A n l)).comp (by fun_prop :
      Measurable (fun η : S → α => fun i : Fin n => η ⟨i.val,i.isLt⟩))
  have hg : Measurable g := (Many.measurable_series A l).comp (by fun_prop :
    Measurable (fun η : T → α => fun i => η ⟨i+n,Nat.le_add_left n i⟩))
  exact (hi.indepFun_set S T hd (fun i => measurable_pi_apply i)).comp hf hg

lemma read_mass (A : Alphabet α) (l : ℝ) (n : ℕ) (v : ℝ) :
    (seqLaw A).real ((read A l n) ⁻¹' {v}) = weight A l n v := by
  let f := ({v} : Set ℝ).indicator (1 : ℝ → ℝ)
  have he : (fun ω => f (Many.partialSum A l n ω)) =
      ((read A l n) ⁻¹' {v}).indicator (1 : (ℕ → α) → ℝ) := by
    funext ω
    simp only [f,Set.indicator,read,first_val,Set.mem_preimage,Pi.one_apply]
  have hm : Measurable (read A l n) :=
    (measurable_of_countable (val A n l)).comp (Many.measurable_first n)
  rw [← integral_indicator_one (hm (measurableSet_singleton _)),← he,
    Many.prefix_expectation A l n f]
  simp only [Many.prefixTest,Tensor.Law.mean,f,Set.indicator,Renyi.weight,Renyi.fiberMass,
    Set.mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero]

lemma joint (A : Alphabet α) (l : ℝ) (n : ℕ) (v : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    (seqLaw A).real ((read A l n) ⁻¹' {v} ∩ rest A l n ⁻¹' E) =
      weight A l n v * (law A l).real E := by
  have hm : Measurable (rest A l n) :=
    (Many.measurable_series A l).comp (by fun_prop :
      Measurable (fun (ω : ℕ → α) (i : ℕ) => ω (i+n)))
  rw [← read_mass,← rest_map A l n,measureReal_def,measureReal_def,measureReal_def,
    Measure.map_apply hm he,(independent A l n).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton _) he,ENNReal.toReal_mul]

end
end Astra.Fibres
