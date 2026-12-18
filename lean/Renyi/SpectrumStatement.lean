import Renyi.Statement

/-!
# A single entropy transform for orders zero through infinity

Only the definitions for finite series, the distribution and the dimension
limits from Renyi.Statement are used. All logarithms are natural.
-/
open MeasureTheory Metric Real Filter Topology
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

/-- Interpolate reciprocals of orders between 1 and q.
At u = 0 the term containing the entropy is killed by its coefficient. -/
def harmonic (q : ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  if u = 0 then 1 else
  if q = ⊤ then (if u = 1 then ⊤ else ENNReal.ofReal (1/(1-u)))
  else ENNReal.ofReal (q.toReal / (q.toReal + (1-q.toReal)*u))

/-- Input a profile of discrete entropy rates, in nats per digit, and
the logarithm of the reciprocal contraction. Output the dimension profile. -/
def transform (h : ℝ≥0∞ → ℝ) (χ : ℝ) (q : ℝ≥0∞) : ℝ :=
  ⨅ u : Set.Icc (0:ℝ) 1, (1-(u:ℝ)) + (u:ℝ)*(h (harmonic q u) / χ)

variable {α : Type} [MeasurableSpace α] [Fintype α]
    (p : Measure α) (d : α → ℝ) (l : ℝ)

def shannon (n : ℕ) := ∑ w : Fin n → α, weight p w * (-log (atom p d l w))

/-- Rényi entropies of the exact sum of the first n letters, with the
Shannon and largest-atom conventions at the exceptional orders. -/
def entropy (q : ℝ≥0∞) (n : ℕ) :=
  if q = ⊤ then -log (largestAtom p d l n)
  else if q = 1 then shannon p d l n else blockEntropy p d l q.toReal n

def profile (q : ℝ≥0∞) :=
  ⨅ n : ℕ, entropy p d l q (n+1) / ((n:ℝ)+1)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)

def HasInformationDimension (s : ℝ) : Prop :=
  Tendsto (fun r => (∫ x, log (μ.real (closedBall x r)) ∂μ) / log r) (𝓝[>] 0) (𝓝 s)

/-- Includes order 0 via inverse ball masses and order infinity via
the maximum over all centers. The order 1 formula averages the logarithm. -/
def AtOrder (q : ℝ≥0∞) (s : ℝ) : Prop :=
  if q = ⊤ then HasMaxDimension μ s
  else if q = 1 then HasInformationDimension μ s else HasDimension μ q.toReal s

def ExactDimensional (s : ℝ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 s)

/-- A power-law bound on the probability of a fixed deviation at radius r. -/
def Concentrates (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    μ.real {x | ε ≤ |log (μ.real (closedBall x r)) / log r - s|} ≤ r^c

/-- A formula without restrictions on overlaps, separation or the arithmetic of l. -/
def SpectrumFormula [IsProbabilityMeasure p] : Prop :=
  ∀ q : ℝ≥0∞,
    Tendsto (fun n : ℕ => entropy p d l q n / n) atTop (𝓝 (profile p d l q)) ∧
    AtOrder (distribution p d l) q (transform (profile p d l) (log |l|⁻¹) q)

end
end Astra.RandomSeries
