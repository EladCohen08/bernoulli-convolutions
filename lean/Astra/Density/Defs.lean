import Mathlib

/-!
# Binary Bernoulli convolutions: definitions and the target statement
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Astra.Density

/-- The law of one biased bit: `true` (digit 1) has probability `p` (clipped to `[0,1]`). -/
noncomputable def bitMeasure (p : ℝ) : Measure Bool :=
  bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one p)

instance (p : ℝ) : IsProbabilityMeasure (bitMeasure p) := by
  unfold bitMeasure; infer_instance

/-- The i.i.d. bit sequence. -/
noncomputable def bitsMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bitMeasure p

instance (p : ℝ) : IsProbabilityMeasure (bitsMeasure p) := by
  unfold bitsMeasure; infer_instance

/-- Digit value of a bit. -/
def dig (b : Bool) : ℝ := if b then 1 else 0

/-- The random sum `∑ λ^i D_i`. -/
noncomputable def bcSum (lam : ℝ) (ω : ℕ → Bool) : ℝ := ∑' i, lam ^ i * dig (ω i)

/-- The (binary, `{0,1}`-digit) Bernoulli convolution with contraction `lam` and bias `p`. -/
noncomputable def bernoulliConv (lam p : ℝ) : Measure ℝ := (bitsMeasure p).map (bcSum lam)

/-- **Target.** For rational `1/2 < λ < 1` and bias `0 < p < 1`, the Bernoulli convolution is
absolutely continuous iff the entropy of one bit exceeds `log (1/λ)`. -/
def Target : Prop :=
  ∀ lam : ℚ, (1 / 2 : ℚ) < lam → lam < 1 → ∀ p : ℝ, 0 < p → p < 1 →
    (bernoulliConv (lam : ℝ) p ≪ volume ↔ Real.log (1 / (lam : ℝ)) < Real.binEntropy p)

end Astra.Density
