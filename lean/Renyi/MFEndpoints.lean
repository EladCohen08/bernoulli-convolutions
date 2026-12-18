import Renyi.MFInterior

/-! # The closed interval of level exponents detected by nonnegative moments -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

/-- Smallest local dimension. -/
def minExponent (l : ℝ) := endSlope (profile p d l) (log |l|⁻¹)

/-- Exponent at the support dimension, using one-sided differentiation at zero.
Larger exponents may exist. -/
def supportExponent (l : ℝ) := firstSlope (pressure p d l)

theorem exponent_order (hl : l ≠ 0) (hu : |l| < 1) :
    minExponent p d l ≤ supportExponent p d l := (full_bounds p d hl hu).order

theorem support_derivative (hl : l ≠ 0) (hu : |l| < 1) :
    HasDerivWithinAt (pressure p d l) (-supportExponent p d l) (Set.Ici 0) 0 :=
  (full_bounds p d hl hu).right_derivative (pressure_convex p d hl hu)

theorem minimum_limit (hl : l ≠ 0) (hu : |l| < 1) :
    Tendsto (fun t : ℝ => -pressure p d l t/t) atTop (𝓝 (minExponent p d l)) :=
  (full_bounds p d hl hu).tail_slope

theorem empty_below_minimum (hl : l ≠ 0) (hu : |l| < 1) (ha : a < minExponent p d l) :
    level (distribution p d l) a = ∅ := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  obtain ⟨t,ht,he⟩ := (full_bounds p d hl hu).negative ha
  exact empty_of_negative (full p d hl hu).2.thick ht (moment_dimension p d hl hu ht.le) he

/-- The only possible obstruction is a strict interior slope at the unique
high-order saturation corner. The result includes both limiting endpoints. -/
theorem spectrum_or_interior (hl : l ≠ 0) (hu : |l| < 1)
    (ha : minExponent p d l ≤ a) (ha' : a ≤ supportExponent p d l) :
    realizes (distribution p d l) a (spectrumValue (pressure p d l) a) ∨
      (minExponent p d l < a ∧ a < supportExponent p d l ∧
        ∃ q : ℝ, 1 < q ∧ InteriorSlope (pressure p d l) q a ∧
          profile p d l (ENNReal.ofReal q) = log |l|⁻¹ ∧ log |l|⁻¹ < profile p d l 1 ∧
          a < 1 ∧ spectrumValue (pressure p d l) a = a*q+(1-q) ∧
          ¬ DifferentiableAt ℝ (pressure p d l) q) := by
  have H := full_bounds p d hl hu
  have hs := H.boundary ha ha'
  by_cases hn : admissible (profile p d l) (log |l|⁻¹) a (spectrumValue (pressure p d l) a)
  · exact Or.inl (admissible_realizes p d hl hu hs hn)
  rcases boundary_or_corner p d hl hu hs with h|⟨q,hq,hs',he,hh,ha,hb,hd⟩
  · exact Or.inl h
  have hi := (regular p d hl hu).interior_slope hq hs' hh.le ha hb hn
  have ht := H.interior_range (pressure_convex p d hl hu) (zero_lt_one.trans hq) hi
  exact Or.inr ⟨ht.1,ht.2,q,hq,hi,he,hh,ha,hb,hd⟩

theorem subcritical_spectrum (hl : l ≠ 0) (hu : |l| < 1)
    (hc : profile p d l 1 ≤ log |l|⁻¹)
    (ha : minExponent p d l ≤ a) (ha' : a ≤ supportExponent p d l) :
    realizes (distribution p d l) a (spectrumValue (pressure p d l) a) :=
  boundary_subcritical p d hl hu hc ((full_bounds p d hl hu).boundary ha ha')

/-- The minimum exponent is attained, even if its level has dimension zero. -/
theorem minimum_level (hl : l ≠ 0) (hu : |l| < 1) :
    realizes (distribution p d l) (minExponent p d l)
      (spectrumValue (pressure p d l) (minExponent p d l)) ∧
    Tendsto (fun t => minExponent p d l*t+pressure p d l t) atTop
      (𝓝 (spectrumValue (pressure p d l) (minExponent p d l))) :=
  ⟨(spectrum_or_interior p d hl hu le_rfl (exponent_order p d hl hu)).resolve_right
     fun h => lt_irrefl _ h.1,
    (full_bounds p d hl hu).last_value (pressure_convex p d hl hu)⟩

/-- The left edge of the plateau in the positive-order Legendre transform. -/
theorem support_level (hl : l ≠ 0) (hu : |l| < 1) :
    realizes (distribution p d l) (supportExponent p d l) (pressure p d l 0) := by
  rw [← (full_bounds p d hl hu).first_value (pressure_convex p d hl hu)]
  exact (spectrum_or_interior p d hl hu (exponent_order p d hl hu) le_rfl).resolve_right
    fun h => lt_irrefl _ h.2.1

#print axioms subcritical_spectrum
#print axioms spectrum_or_interior
#print axioms minimum_level
#print axioms support_level

end
end Astra.RandomSeries
