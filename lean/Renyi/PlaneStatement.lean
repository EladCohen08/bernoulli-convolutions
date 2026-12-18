import Renyi.SpectrumStatement
import Mathlib.Analysis.Complex.Basic

/-! # The complex series and the prediction on the imaginary axis -/
open Real MeasureTheory
open Complex (I)
open scoped ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [MeasurableSpace α] (p : Measure α) [IsProbabilityMeasure p]

def complexLaw (d : α → ℂ) (z : ℂ) : Measure ℂ :=
  (Measure.infinitePi (fun _ : ℕ => p)).map (fun ω : ℕ → α => ∑' i, z^i * d (ω i))

variable [Fintype α] (d : α → ℝ) (ρ : ℝ)

/-- Pair two real series with signed ratio -ρ². A complex affine change of
the digit positions only changes the placement and scale of the result. -/
def AxisFormula (a b : ℂ) : Prop :=
  ∀ q : ℝ≥0∞,
    AtOrder (complexLaw p (fun i => a+b*(d i:ℂ)) (ρ*I)) q
      (2 * transform (profile p d (-(ρ^2))) (log (ρ^2)⁻¹) q)

end
end Astra.RandomSeries
