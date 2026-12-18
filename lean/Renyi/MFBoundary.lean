import Renyi.MFContact

/-! # Endpoints and nonemptiness of the level set at a sharp supporting line -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

/-- Includes nonemptiness even when the predicted dimension is zero. -/
def realizes (μ : Measure ℝ) (a b : ℝ) : Prop :=
  0 ≤ b ∧ (level μ a).Nonempty ∧ dimH (level μ a) = ENNReal.ofReal b

lemma typical_realizes (hl : l ≠ 0) (hu : |l| < 1)
    (hh : log |l|⁻¹ ≤ profile p d l 1) :
    realizes (distribution p d l) 1 1 := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  have ht := typical_level p d hl hu
  dsimp only at ht
  have he := exact_dimension p d hl hu
  have hk := min_eq_left ((one_le_div (Low.gap_pos hl hu)).mpr hh)
  rw [hk] at ht he
  have hs : ∀ᵐ x ∂distribution p d l, x ∈ (distribution p d l).support := Measure.support_mem_ae
  obtain ⟨x,hx,hs⟩ := (he.and hs).exists
  refine ⟨zero_le_one,⟨x,fun r hr => ?_,hx⟩,ht⟩
  have hp := (Measure.mem_support_iff_forall x).mp hs _ (closedBall_mem_nhds _ hr)
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

lemma admissible_realizes (hl : l ≠ 0) (hu : |l| < 1)
    (hs : Multifractal.Boundary (pressure p d l) a b)
    (hh : admissible (profile p d l) (log |l|⁻¹) a b) :
    realizes (distribution p d l) a b := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  let D := fun t : ℝ => transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal t)
  have hd : ∀ t, 0 < t → Orders.HasLqDimension (distribution p d l) t (D t) :=
    fun _ ht => moment_dimension p d hl hu ht.le
  have hm := (full p d hl hu).2.thick
  obtain ⟨hx,hb⟩ := (level_witness p d hl hu hh).realize hm hd hs.sharp
  refine ⟨?_,hx,le_antisymm ?_ hb⟩
  · by_contra! hn
    obtain ⟨t,ht,he⟩ := hs.near 0 hn
    exact hx.ne_empty (empty_of_negative hm ht (hd t ht) he)
  apply ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto b).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi b)))
  filter_upwards [eventually_mem_nhdsWithin] with c hc
  obtain ⟨t,ht,he⟩ := hs.near c hc
  exact (level_upper p d hl hu ht.le a).trans (ENNReal.ofReal_le_ofReal he.le)

/-- The intercept of a sharp supporting line gives the level dimension unless
a finite high-order corner with strictly supercritical Shannon entropy intervenes. -/
theorem boundary_or_corner (hl : l ≠ 0) (hu : |l| < 1)
    (hs : Multifractal.Boundary (pressure p d l) a b) :
    realizes (distribution p d l) a b ∨
      ∃ q : ℝ, 1 < q ∧ Supports (pressure p d l) q a b ∧
        profile p d l (ENNReal.ofReal q) = log |l|⁻¹ ∧ log |l|⁻¹ < profile p d l 1 ∧
        a < 1 ∧ b = a*q+(1-q) ∧ ¬ DifferentiableAt ℝ (pressure p d l) q := by
  have H := regular p d hl hu
  rcases H.boundary_alternatives hs with h|⟨rfl,rfl,h⟩|⟨t,ht,hs'⟩
  · exact Or.inl (admissible_realizes p d hl hu hs h)
  · exact Or.inl (typical_realizes p d hl hu h)
  rcases H.alternatives (zero_lt_one.trans ht) hs' with h|⟨rfl,rfl,h⟩|h
  · exact Or.inl (admissible_realizes p d hl hu hs h)
  · exact Or.inl (typical_realizes p d hl hu h)
  exact Or.inr ⟨t,ht,hs',h.2⟩

theorem boundary_subcritical (hl : l ≠ 0) (hu : |l| < 1)
    (hc : profile p d l 1 ≤ log |l|⁻¹)
    (hs : Multifractal.Boundary (pressure p d l) a b) : realizes (distribution p d l) a b := by
  rcases boundary_or_corner p d hl hu hs with h|⟨_,_,_,_,he,_⟩
  · exact h
  exact False.elim (hc.not_gt he)

end
end Astra.RandomSeries
