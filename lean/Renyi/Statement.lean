import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The statement in terms of the letter law alone

The definitions in this file only use Mathlib. Equal prefix sums are merged
at their full precision, before moments or maximum masses are taken.
-/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [MeasurableSpace α] (p : Measure α) (d : α → ℝ) (l : ℝ)

/-- The distribution of the infinite i.i.d. series. -/
def distribution [IsProbabilityMeasure p] : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => p)).map (fun ω : ℕ → α => ∑' i, l^i * d (ω i))

def value {n : ℕ} (w : Fin n → α) : ℝ := ∑ i, l^i.val * d (w i)

def weight {n : ℕ} (w : Fin n → α) : ℝ := ∏ i, p.real {w i}

variable [Fintype α]

def atom {n : ℕ} (w : Fin n → α) :=
  ∑ v : Fin n → α, if value d l v = value d l w then weight p v else 0

/-- Each word contributes its mass times the (q−1)-st power of the
mass of its atom. Summing over that atom therefore gives the q-th power. -/
def blockEntropy (q : ℝ) (n : ℕ) :=
  -log (∑ w : Fin n → α, weight p w * atom p d l w ^ (q-1)) / (q-1)

def rate (q : ℝ) := ⨅ n : ℕ, blockEntropy p d l q (n+1) / (n+1 : ℝ)

def largestAtom (n : ℕ) := ⨆ w : Fin n → α, atom p d l w

def minRate := ⨅ n : ℕ, -log (largestAtom p d l (n+1)) / (n+1 : ℝ)

/-- The limit is over all real radii tending to zero from above. -/
def HasDimension {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q s : ℝ) : Prop :=
  Tendsto (fun r => log (∫ x, μ.real (closedBall x r) ^ (q-1) ∂μ) / ((q-1)*log r))
    (𝓝[>] 0) (𝓝 s)

def HasMaxDimension {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) : Prop :=
  Tendsto (fun r => log (⨆ x, μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 s)

/-- The intersection of two limits is intentional. Existence of both
limits, and their values, are part of the claim. -/
def DimensionFormula [IsProbabilityMeasure p] (q : ℝ) : Prop :=
  Tendsto (fun n : ℕ => blockEntropy p d l q n / n) atTop (𝓝 (rate p d l q)) ∧
    HasDimension (distribution p d l) q (min 1 (rate p d l q / log |l|⁻¹))

def MaxDimensionFormula [IsProbabilityMeasure p] : Prop :=
  Tendsto (fun n : ℕ => -log (largestAtom p d l n) / n) atTop (𝓝 (minRate p d l)) ∧
    HasMaxDimension (distribution p d l) (min 1 (minRate p d l / log |l|⁻¹))

end
end Astra.RandomSeries
