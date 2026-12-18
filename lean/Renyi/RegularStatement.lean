import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Continuity with a modulus smaller than every negative power of a logarithm -/
open MeasureTheory Real
namespace Astra.Regularity
noncomputable section

/-- Uniform control of oscillation on intervals of length exp(−R). -/
def RapidModulus (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x y R : ℝ), 0 ≤ R → |x-y| ≤ exp (-R) →
    (1+R)^k * |f x-f y| ≤ C

def ContinuousDensity (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 ≤ f x) ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (f x))

def RapidDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousDensity μ f ∧ (∃ C : ℝ, ∀ x, f x ≤ C) ∧ RapidModulus f

/-- Absolute integrability of the characteristic function with all logarithmic weights. -/
def RapidFourier (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun t => (1+log (2+|t|))^k * ‖charFun μ t‖) volume

end
end Astra.Regularity
