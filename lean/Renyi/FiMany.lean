import Renyi.FiBranches
import Renyi.RVAffine

/-! # An almost surely typical selection remains large in almost every fibre -/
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

lemma list_size {s t : Finset ℝ} {E : ℝ → Set ℝ}
    (he : ∀ v, x ∈ E v → v ∈ t ∧ (t.card : ℝ) ≤ b) (hb : 0 ≤ b) :
    ((s.filter (fun v => x ∈ E v)).card : ℝ) ≤ b := by
  by_cases h : (t.card : ℝ) ≤ b
  · exact (Nat.cast_le.mpr (card_le_card fun v hv => (he v (mem_filter.mp hv).2).1)).trans h
  have hz : s.filter (fun v => x ∈ E v) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun v hv => h (he v (mem_filter.mp hv).2).2
  rwa [hz,card_empty,Nat.cast_zero]

theorem many (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hac : law A l ≪ volume)
    (hb : b < Many.rate A l - log |l|⁻¹) (S : ℕ → Finset ℝ)
    (hs : ∀ᵐ ω ∂seqLaw A, ∀ᶠ n : ℕ in atTop, read A l n ω ∈ S n) :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ᶠ n : ℕ in atTop,
      exp (b*n) < ((compatible (S n) (law A l).support (l^n) x).card : ℝ) := by
  let K := (law A l).support
  let T (n : ℕ) (x : ℝ) := compatible (S n) K (l^n) x
  have hk : IsCompact K := compact_support A hl hu
  have hmeas (n : ℕ) : Measurable (fun x => ((T n x).card : ℝ)) :=
    compatible_meas _ hk _
  let E (n : ℕ) (v : ℝ) := {x | v ∈ S n ∧ x ∈ branch K (l^n) v ∧
    ((T n x).card : ℝ) ≤ exp (b*n)}
  have hm (n v) : MeasurableSet (E n v) :=
    (MeasurableSet.const _).inter ((branch_compact hk _ _).measurableSet.inter
      (measurableSet_le (hmeas n) measurable_const))
  have hc (n : ℕ) (x : ℝ) :
      ((@Finset.filter ℝ (fun v => x ∈ E n v) (fun _ => Classical.propDecidable _) (atoms A l n)).card : ℝ) ≤ exp (b*n) := by
    exact list_size (s := atoms A l n) (E := E n) (t := T n x) (x := x) (b := exp (b*n)) (fun _ hv =>
      ⟨mem_compatible.mpr ⟨hv.1,hv.2.1⟩,hv.2.2⟩) (exp_pos _).le
  have hset : MeasurableSet {x | ∀ᶠ n : ℕ in atTop, exp (b*n) < ((T n x).card : ℝ)} := by
    simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (hmeas n)
  apply (show volume.restrict K ≪ law A l from spread A hl hu hac).ae_le
  apply (ae_map_iff (Many.measurable_series A l).aemeasurable hset).mpr
  filter_upwards [miss A hl hu hac hb E hm hc,hs] with ω hω ht
  filter_upwards [hω,ht] with n hn hv
  exact lt_of_not_ge fun h => hn ⟨hv,reaches A hl hu n ω,h⟩

#print axioms many

end
end Astra.Fibres
