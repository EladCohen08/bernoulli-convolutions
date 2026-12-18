import Renyi.SpectrumStatement

/-! # A two-sided estimate uniform over the entire range of orders -/
open Real MeasureTheory
open scoped ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] (p : Measure α)
    (d : α → ℝ) (l : ℝ)

def blockProfile (n : ℕ) (q : ℝ≥0∞) := entropy p d l q n / n

def Estimate (E : ℝ) (s : ℕ) : Prop :=
  0 ≤ E ∧ ∀ n : ℕ, 0 < n → ∀ q : ℝ≥0∞,
    0 ≤ profile p d l q ∧ profile p d l q ≤ blockProfile p d l n q ∧
    blockProfile p d l n q ≤ profile p d l q + (E+s*log n)/n

def SpectrumEstimate (E : ℝ) (s : ℕ) : Prop :=
  Estimate p d l E s ∧ ∀ n : ℕ, 0 < n → ∀ q : ℝ≥0∞,
    let χ := log |l|⁻¹
    transform (profile p d l) χ q ≤ transform (blockProfile p d l n) χ q ∧
    transform (blockProfile p d l n) χ q ≤
      transform (profile p d l) χ q + (E+s*log n)/(n*χ)

end
end Astra.RandomSeries
