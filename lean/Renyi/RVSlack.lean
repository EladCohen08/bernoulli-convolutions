import Renyi.RVLists

/-! # Strict entropy surplus from a supporting line at order zero -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)
variable {α : Type} [Fintype α] (A : Alphabet α) {l a b c q : ℝ}

lemma cost_loss (hq : 0 ≤ q) (n : ℕ) :
    log (en (wordLaw A n) (val A n l) 0) - q * (Free.logBudget A * n) ≤ log (en (wordLaw A n) (val A n l) q) := by
  let B := Free.logBudget A * n
  have he : exp (-(q*B)) * en (wordLaw A n) (val A n l) 0 ≤ en (wordLaw A n) (val A n l) q := by
    rw [Low.en_full (Free.full_word A n),Low.en_full (Free.full_word A n),← Law.mul]
    apply Law.mono
    intro x
    have hp := Law.cell_pos _ (Free.full_word A n) (val A n l) x
    have hh := log_le_log (Free.full_word A n x) (Low.weight_le_cell _ (val A n l) x)
    have hs : -B ≤ log ((wordLaw A n).cell (val A n l) x) := by
      unfold B
      linarith only [Free.word_surprise A x,hh]
    rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs hq])
  have hp := en_pos (wordLaw A n) (val A n l) 0
  have hh := log_le_log (mul_pos (exp_pos _) hp) he
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,add_comm,← sub_eq_add_neg] at hh
  exact hh


lemma free_loss (l : ℝ) (hq : 0 ≤ q) :
    Low.rates A l 0 - q * Free.logBudget A ≤ freeEnergy A l q := by
  have he : Low.rates A l 0 = freeEnergy A l 0 := by simp [freeEnergy]
  rw [he]
  apply le_of_tendsto_of_tendsto
    ((freeBlock_limit A l 0 le_rfl).sub_const (q * Free.logBudget A))
    (freeBlock_limit A l q hq)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := div_le_div_of_nonneg_right (cost_loss A (l := l) hq n)
    (by positivity : 0 ≤ (n:ℝ))
  rw [sub_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
  exact h

lemma raise_line (hh : b < Low.rates A l 0)
    (hs : ∀ t : ℝ, 0 < t → b ≤ freeEnergy A l t + t*a) (hc : a < c) :
    ∃ b' : ℝ, b < b' ∧ ∀ t : ℝ, 0 < t → b' ≤ freeEnergy A l t + t*c := by
  obtain ⟨w,hw,hw'⟩ := exists_between hh
  have h : ∀ᶠ t : ℝ in 𝓝 0, w < Low.rates A l 0 - t * Free.logBudget A + t*c :=
    ((show Continuous (fun t : ℝ => Low.rates A l 0 - t * Free.logBudget A + t*c)
      by fun_prop).tendsto 0).eventually (eventually_gt_nhds (by simpa using hw'))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min w (b+δ*(c-a)),lt_min hw (lt_add_of_pos_right _ (by
    exact mul_pos hδ (sub_pos.mpr hc))),?_⟩
  intro t ht
  rcases lt_or_ge t δ with h|h
  · apply (min_le_left _ _).trans
    have h' := hδ' (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using h)
    linarith only [h',free_loss A l ht.le]
  apply (min_le_right _ _).trans
  linarith only [hs t ht,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc.le)]

lemma first_line (hl : l ≠ 0) (hu : |l| < 1)
    (hh : log |l|⁻¹ < Low.rates A l 0) (hs : Low.rates A l 1 ≤ log |l|⁻¹)
    (he : Bounds (metricPressure (Low.rates A l) (log |l|⁻¹))
      (endSlope (Low.rates A l) (log |l|⁻¹)))
    (t : ℝ) (ht : 0 < t) :
    log |l|⁻¹ ≤ freeEnergy A l t +
      t*(firstSlope (metricPressure (Low.rates A l) (log |l|⁻¹)) * log |l|⁻¹) := by
  let H := regular_rates A hl hu
  let P := metricPressure (Low.rates A l) (log |l|⁻¹)
  have h0 : P 0 = 1 := by
    simp only [P,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      RandomSeries.transform_zero _ H.pos,min_eq_left ((one_le_div H.pos).mpr hh.le)]
  have hz : 1 ≤ firstSlope P*t+P t := by
    have ha : (P 0-P t)/t ≤ firstSlope P := he.slope_le t ht
    linarith only [h0,(div_le_iff₀ ht).mp ha]
  have hb : 1 ≤ firstSlope P*t+discretePressure (Low.rates A l) (log |l|⁻¹) t :=
    hz.trans (add_le_add le_rfl (H.subcritical hs t))
  have hr := mul_le_mul_of_nonneg_right hb H.pos.le
  rw [one_mul,add_mul,discretePressure,mul_assoc (1-t),div_mul_cancel₀ _ H.pos.ne'] at hr
  unfold freeEnergy
  apply hr.trans_eq
  change _ = _ + t*(firstSlope P * log |l|⁻¹)
  ring

end
end Astra.Scenery
