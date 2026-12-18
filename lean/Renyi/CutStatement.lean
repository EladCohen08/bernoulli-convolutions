import Renyi.StationaryStatement

/-! # Bounds on dependence at a cut between consecutive blocks -/
open Real MeasureTheory Filter Topology Metric
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ)

/-- A one-sided bound on the joint probability of two exact sums.
The factor D may depend on the position of the cut. -/
def CutBound (m : ℕ) (D : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z w : ℝ, P.real {x | observation T d l m x = z ∧
    observation T d l n (T^[m] x) = w} ≤
    D*(P.real {x | observation T d l m x = z} * P.real {x | observation T d l n x = w})

/-- Stationary sources of finite memory satisfy a uniform cut bound.
The condition here also permits subexponential deterioration. -/
def LightCuts : Prop :=
  ∃ D : ℕ → ℝ, (∀ m, 1 ≤ D m) ∧ (∀ m, CutBound P T d l m (D m)) ∧
    Tendsto (fun m => log (D m) / m) atTop (𝓝 0)

/-- Rényi entropy of the distribution of the observed finite sum, for q > 1. -/
def blockEntropy (q : ℝ) (n : ℕ) :=
  -log (∫ x, P.real {y | observation T d l n y = observation T d l n x} ^ (q-1) ∂P) / (q-1)

def rate (q : ℝ) := liminf (fun n : ℕ => blockEntropy P T d l q n / n) atTop

def DimensionFormula (q : ℝ) : Prop :=
  Tendsto (fun n : ℕ => blockEntropy P T d l q n / n) atTop (𝓝 (rate P T d l q)) ∧
  Tendsto (fun r => log (∫ x, (distribution P T d l).real (closedBall x r) ^ (q-1)
      ∂distribution P T d l) / ((q-1)*log r)) (𝓝[>] 0)
    (𝓝 (min 1 (rate P T d l q / (-log |l|))))

end
end Astra.Stationary
