import Renyi.MFObserved

/-! # Multifractal formalism at positive orders, up to a possible saturation corner -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

/-- The sign convention is convex. This is the negative of the common τ function. -/
def pressure (l : ℝ) := metricPressure (profile p d l) (log |l|⁻¹)

theorem pressure_convex (hl : l ≠ 0) (hu : |l| < 1) :
    ConvexOn ℝ (Set.Ici 0) (pressure p d l) := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact moment_convex (full p d hl hu).2.thick (D := fun x =>
    transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal x)) (fun _ => moment_dimension p d hl hu)

/-- The Hausdorff dimension of the typical level for the entire parameter range. -/
theorem typical_level (hl : l ≠ 0) (hu : |l| < 1) :
    let a := min 1 (profile p d l 1 / log |l|⁻¹)
    dimH (level (distribution p d l) a) = ENNReal.ofReal a := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact typical_dimension (full p d hl hu).2.thick (exact_dimension p d hl hu)

/-- At a supporting line, a failure of the dimension formula forces a corner
where the exact order-q entropy rate meets the logarithmic contraction,
with strict supercriticality at order one. This makes no assertion that
failure really occurs there. -/
theorem level_or_corner (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 < q)
    (hs : Supports (pressure p d l) q a b) :
    dimH (level (distribution p d l) a) = ENNReal.ofReal b ∨
      (1 < q ∧ profile p d l (ENNReal.ofReal q) = log |l|⁻¹ ∧
        log |l|⁻¹ < profile p d l 1 ∧ a < 1 ∧ b = a*q+(1-q) ∧
        ¬ DifferentiableAt ℝ (pressure p d l) q) := by
  rcases (regular p d hl hu).alternatives hq hs with h|⟨rfl,rfl,h⟩|h
  · exact Or.inl (level_dimension p d hl hu hq h hs.1)
  · have he := typical_level p d hl hu
    dsimp only at he
    rw [min_eq_left ((one_le_div (Low.gap_pos hl hu)).mpr h)] at he
    exact Or.inl he
  exact Or.inr h

/-- No differentiability assumption is needed on the low-order side. -/
theorem level_low (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 < q) (hr : q ≤ 1)
    (hs : Supports (pressure p d l) q a b) :
    dimH (level (distribution p d l) a) = ENNReal.ofReal b :=
  (level_or_corner p d hl hu hq hs).resolve_right (fun h => hr.not_gt h.1)

/-- At or below the Shannon threshold every positive-order supporting line works. -/
theorem level_subcritical (hl : l ≠ 0) (hu : |l| < 1)
    (hc : profile p d l 1 ≤ log |l|⁻¹) (hq : 0 < q)
    (hs : Supports (pressure p d l) q a b) :
    dimH (level (distribution p d l) a) = ENNReal.ofReal b :=
  (level_or_corner p d hl hu hq hs).resolve_right (fun h => hc.not_gt h.2.2.1)

/-- Every positive differentiability point yields a level of the predicted size,
even in the presence of arbitrary exact or approximate coincidences. -/
theorem level_derivative (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 < q)
    (hd : HasDerivAt (pressure p d l) (-a) q) :
    dimH (level (distribution p d l) a) = ENNReal.ofReal (a*q + pressure p d l q) :=
  (level_or_corner p d hl hu hq (support_of_derivative (pressure_convex p d hl hu) hq hd)
    ).resolve_right (fun h => h.2.2.2.2.2 hd.differentiableAt)

end
end Astra.RandomSeries
