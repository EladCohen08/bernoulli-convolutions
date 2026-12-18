import Renyi.SpectrumCoordinates

/-! # The spectrum theorem for finite i.i.d. random series on the line

Only Renyi.Statement and Renyi.SpectrumStatement are needed to read the
statements here. Zero letter probabilities, repeated digit values and
signed contractions are allowed.
-/
open Real MeasureTheory Filter Topology
open scoped ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l : ℝ}

/-- A single transform of the discrete profile gives all metric dimensions.
Both limits exist at every order, from zero to infinity. -/
theorem spectrum (hl : l ≠ 0) (hu : |l| < 1) : SpectrumFormula p d l := by
  obtain ⟨hd,he⟩ := full p d hl hu
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact fun q => ⟨hd q,he.eval q⟩

/-- Deviations of the local dimension estimate have power-law probability bounds. -/
theorem concentration (hl : l ≠ 0) (hu : |l| < 1) :
    Concentrates (distribution p d l) (min 1 (profile p d l 1 / log |l|⁻¹)) := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  have h := (full p d hl hu).2
  rw [← transform_one _ (Low.gap_pos hl hu)]
  exact h.nearby.concentrates h.thick

/-- The local dimension exists at almost every point, along all real radii. -/
theorem exact_dimension (hl : l ≠ 0) (hu : |l| < 1) :
    ExactDimensional (distribution p d l) (min 1 (profile p d l 1 / log |l|⁻¹)) := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact Low.exact_of_concentrates (concentration p d hl hu)

theorem information_dimension (hl : l ≠ 0) (hu : |l| < 1) :
    HasInformationDimension (distribution p d l) (min 1 (profile p d l 1 / log |l|⁻¹)) := by
  have h := (spectrum p d hl hu 1).2
  rwa [AtOrder,ite_eq_right ENNReal.one_ne_top,ite_eq_left rfl,
    transform_one _ (Low.gap_pos hl hu)] at h

lemma harmonic_zero {u : ℝ} (hu : 0 < u) : harmonic 0 u = 0 := by
  simp [harmonic,hu.ne']

theorem transform_zero (h : ℝ≥0∞ → ℝ) {χ : ℝ} (hc : 0 < χ) :
    transform h χ 0 = min 1 (h 0/χ) :=
  transform_endpoint hc (fun _ hu _ => by rw [harmonic_zero hu])

theorem zero_dimension (hl : l ≠ 0) (hu : |l| < 1) :
    HasDimension (distribution p d l) 0 (min 1 (profile p d l 0 / log |l|⁻¹)) := by
  have h := (spectrum p d hl hu 0).2
  rwa [AtOrder,ite_eq_right ENNReal.zero_ne_top,ite_eq_right zero_ne_one,
    ENNReal.toReal_zero,transform_zero _ (Low.gap_pos hl hu)] at h

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.spectrum
#print axioms Astra.RandomSeries.concentration
#print axioms Astra.RandomSeries.exact_dimension
#print axioms Astra.RandomSeries.information_dimension
#print axioms Astra.RandomSeries.zero_dimension
