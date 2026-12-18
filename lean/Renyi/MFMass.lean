import Renyi.MFCover

/-! # The mass distribution principle with a vanishing loss in the exponent -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

/-- Points in the support with a given local dimension. -/
def level (μ : Measure ℝ) (a : ℝ) : Set ℝ :=
  {x | (∀ r : ℝ, 0 < r → 0 < μ.real (closedBall x r)) ∧
    Tendsto (fun r => log (μ.real (closedBall x r)) / log r) (𝓝[>] 0) (𝓝 a)}

/-- Uniform small-ball control at every smaller positive exponent. -/
def Frostman (ρ : Measure ℝ) (b : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < b → ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ x : ℝ, ρ.real (closedBall x r) ≤ r^d

lemma small_ball_domination {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {d : ℝ} (hd : 0 < d) (h : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ x : ℝ, ρ.real (closedBall x r) ≤ r^d) : ρ ≤ μH[d] := by
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < δ at hδ
  refine Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (δ/2))
    (ENNReal.ofReal_pos.mpr (by linarith)) ?_
  intro s he
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have hf := (he.trans_lt ENNReal.ofReal_lt_top).ne
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  have hlt : (ediam s).toReal < δ := by linarith
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.rpow_ne_top_of_nonneg hd.le hf),← ENNReal.toReal_rpow]
  apply ge_of_tendsto ((Real.continuousAt_rpow_const _ _ (Or.inr hd.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (ediam s).toReal)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with r hr hrδ
  change (ediam s).toReal < r at hr
  have hsub : s ⊆ closedBall x r := by
    intro y hy
    rw [mem_closedBall,← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg.trans hr.le),
      ← edist_dist]
    exact (edist_le_ediam_of_mem hy hx).trans
      ((ENNReal.lt_ofReal_iff_toReal_lt hf).mpr hr).le
  exact (measureReal_mono hsub).trans (hu ⟨ENNReal.toReal_nonneg.trans_lt hr, hrδ⟩ x)

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {b : ℝ}

lemma Frostman.domination (h : Frostman ρ b) {d : ℝ} (hd : 0 < d) (hb : d < b) :
    ρ ≤ μH[d] :=
  small_ball_domination hd (h d hd hb)

lemma Frostman.null (h : Frostman ρ b) {s : Set ℝ} (hs : dimH s < ENNReal.ofReal b) :
    ρ s = 0 := by
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  rw [← ENNReal.ofReal_coe_nnreal] at hd'
  have hd0 : 0 < d := ENNReal.coe_pos.mp (bot_le.trans_lt hd)
  have he : (d:ℝ) < b := lt_of_not_ge fun he => hd'.not_ge (ENNReal.ofReal_le_ofReal he)
  exact measure_zero_of_dimH_lt (Measure.absolutelyContinuous_of_le
    (h.domination (by exact_mod_cast hd0) he)) hd

lemma Frostman.lower (h : Frostman ρ b) {s : Set ℝ} (hs : ρ s ≠ 0) :
    ENNReal.ofReal b ≤ dimH s :=
  le_of_not_gt fun hlt => hs (h.null hlt)

end
end Astra.Multifractal
