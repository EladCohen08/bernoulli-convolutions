import Renyi.FiWords

/-! # Pressure of individual words through the local dimension of the tilted measure -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Low.rates A l 0)

/-- Use the slope at order zero for the tilted alphabet, whose exact overlaps
are merged after the letter probabilities have been raised to the power q. -/
def wordGrowth (A : Alphabet α) (l χ q : ℝ) :=
  log (normalizer A q) - χ * firstSlope (metricPressure (Low.rates (escort A q) l) χ)

lemma word_pos (hn : l ≠ 0) (hu : |l| < 1) (hx : x ∈ (law A l).support) (q : ℝ) (n : ℕ) :
    0 < wordZ A l q n x := by
  rw [word_identity A hn hu]
  exact mul_pos (pow_pos (normalizer_pos ..) _) (Z_pos hn hu
    (by rwa [common_support (A := escort A q) (B := A) rfl hn hu]) _ _)

include hl hb ha hp hs hh in
theorem word_order (q : ℝ) :
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (wordExponent A l q x) atTop (𝓝 (wordGrowth A l (log β) q)) := by
  let B := escort A q
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hh' : log β < Low.rates B l 0 := by rwa [escort_zero]
  have he : (law A l).support = (law B l).support := common_support rfl hn hu
  have H := regular_rates B hn hu
  rw [hl,inv_inv] at H
  have h := fixed_order B hl hb ha hp hs hh' zero_le_one
  rw [growth_one H hh'.le] at h
  rw [he]
  filter_upwards [h,ae_restrict_mem Measure.isClosed_support.measurableSet] with x hx hx'
  have ht := hx.const_add (log (normalizer A q))
  rw [neg_mul,mul_comm _ (log β),← sub_eq_add_neg] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h0
  rw [wordExponent,word_identity A hn hu,log_mul (pow_pos (normalizer_pos ..) _).ne'
    (Z_pos hn hu hx' 1 n).ne',log_pow,add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rfl

end
end Astra.Fibres
