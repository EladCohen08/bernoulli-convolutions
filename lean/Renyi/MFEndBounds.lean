import Renyi.MFBoundary

/-! # Bounds at the support and largest-mass endpoints -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet)
open RandomSeries (transform)

variable {α : Type} [Fintype α] (A : Alphabet α) {l : ℝ}

def endSlope (h : ℝ≥0∞ → ℝ) (χ : ℝ) := min 1 (h ⊤/χ)

structure EndBounds (h : ℝ≥0∞ → ℝ) (χ : ℝ) : Prop where
  left : ∃ K : ℝ, ∀ t : ℝ, 0 < t → t < 1 →
    metricPressure h χ 0 ≤ K*t + metricPressure h χ t
  right : ∀ t : ℝ, 1 < t →
    0 ≤ endSlope h χ * t + metricPressure h χ t ∧
      endSlope h χ * t + metricPressure h χ t ≤ 1

lemma inverse_pressure {q β : ℝ} (hb : 1 < β) (hu : q < 1) :
    (1-q)*Low.lowDim A β⁻¹ q = Low.pressure A β q / log β := by
  rw [Low.lowDim,Low.envelope_inv A hb,abs_of_pos (by positivity : 0 < β⁻¹),inv_inv,
    show (1-q)*log β = log β*(1-q) by ring]
  have := sub_pos.mpr hu
  have := log_pos hb
  field_simp

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma rate_end_bounds (hl : l ≠ 0) (hu : |l| < 1) :
    EndBounds (Low.rates A l) (log |l|⁻¹) := by
  have H := regular_rates A hl hu
  constructor
  · obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
    have hp := sq_pos_of_ne_zero hl
    have hb : 1 < (l^2)⁻¹ := (one_lt_inv₀ hp).mpr (by
      rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
    have he (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
        metricPressure (Low.rates A l) (log |l|⁻¹) t =
          Low.pressure C.A (l^2)⁻¹ t / log (l^2)⁻¹ := by
      rw [metricPressure,Low.low_identity A hl hu ht ht',← Low.grouped_dim C hl hu
        (by decide) ht ht'.le,← inverse_pressure C.A hb ht',inv_inv]
    refine ⟨Free.logBudget C.A / log (l^2)⁻¹,?_⟩
    intro t ht ht'
    rw [he _ le_rfl zero_lt_one,he _ ht.le ht',div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [Low.pressure_loss C.A hb ht.le ht'.le]) (log_pos hb).le
  intro t ht
  obtain ⟨h1,h2⟩ := hTop_sandwich A l ht
  have hp := H.pos
  have hs : endSlope (Low.rates A l) (log |l|⁻¹) =
      min 1 (hTop A l / log |l|⁻¹) := by simp [endSlope,Low.rates]
  rw [hs,H.above ht,discretePressure,Low.rates_high A l ht]
  have hh := sub_pos.mpr ht
  have he := div_le_div_of_nonneg_right h1 hp.le
  constructor
  · rcases le_total 1 (hTop A l / log |l|⁻¹) with h|h
    · rw [min_eq_left h]
      linarith only [le_max_left (1-t) ((1-t)*(Renyi.h A l t / log |l|⁻¹))]
    rw [min_eq_right h]
    have hg := div_le_div_of_nonneg_right h2 hp.le
    rw [div_mul_eq_mul_div,div_right_comm] at hg
    have h' := (le_div_iff₀ hh).mp hg
    rw [mul_div_assoc] at h'
    linarith only [h',le_max_right (1-t) ((1-t)*(Renyi.h A l t / log |l|⁻¹))]
  rw [← max_add_add_left,max_le_iff]
  have ht0 := zero_lt_one.trans ht
  have hU := min_le_left 1 (hTop A l / log |l|⁻¹)
  have hD := (min_le_right 1 (hTop A l / log |l|⁻¹)).trans he
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hU ht0.le]
  linarith only [hU,mul_le_mul_of_nonneg_left hD hh.le]

end
end Astra.Multifractal
