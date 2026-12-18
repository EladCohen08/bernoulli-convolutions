import Renyi.CutStatement

/-! # Exact maximum mass and uniform small-ball exponents -/
open Real MeasureTheory Metric Filter Topology
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ)

def peak (n : ℕ) := ⨆ z : ℝ, P.real {x | observation T d l n x = z}
def peakRate := liminf (fun n : ℕ => -log (peak P T d l n)/n) atTop

def PeakFormula : Prop :=
  Tendsto (fun n : ℕ => -log (peak P T d l n)/n) atTop (𝓝 (peakRate P T d l)) ∧
  Tendsto (rate P T d l) atTop (𝓝 (peakRate P T d l)) ∧
  Tendsto (fun r => log (⨆ z : ℝ, (distribution P T d l).real (closedBall z r)) / log r)
    (𝓝[>] 0) (𝓝 (min 1 (peakRate P T d l / (-log |l|))))

end
end Astra.Stationary
