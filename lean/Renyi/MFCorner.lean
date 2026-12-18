import Renyi.MFSlope

/-! # The sole possible obstruction to the positive-order formalism -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open RandomSeries

variable {h : ℝ≥0∞ → ℝ} {χ q t a b : ℝ}

namespace RegularProfile
variable (H : RegularProfile h χ)
include H

lemma bound_violation (hs : ∀ t : ℝ, 0 < t → b ≤ a*t+metricPressure h χ t) (hn : ¬ admissible h χ a b) :
    ∃ t : ℝ, 1 < t ∧ b ≤ a*t + (1-t) ∧ a*t + discretePressure h χ t < b := by
  have hx : ¬∀ t : ℝ, 0 < t → b ≤ a*t + discretePressure h χ t :=
    fun he => hn ⟨(H.bounds_range hs).1,(H.bounds_range hs).2,he⟩
  push Not at hx
  obtain ⟨t,ht,he⟩ := hx
  have hk := hs t ht
  have hu : 1 < t := lt_of_not_ge fun hlt =>
    he.not_ge (hk.trans (add_le_add le_rfl (H.below hlt)))
  rw [H.above hu,← max_add_add_left] at hk
  exact ⟨t,hu,(le_max_iff.mp hk).resolve_right he.not_ge,he⟩

lemma equal_at_corner (hq : 1 < q) (hs : Supports (metricPressure h χ) q a b)
    (he : metricPressure h χ q = 1-q) (ha : a < 1) :
    h (ENNReal.ofReal q) = χ := by
  have he' := hs.1
  rw [he] at he'
  have hp := H.convex.continuousOn_interior
  rw [interior_Ici] at hp
  have hc := hp.continuousAt (isOpen_Ioi.mem_nhds (zero_lt_one.trans hq))
  have hm : b ≤ a*q + discretePressure h χ q := by
    apply ge_of_tendsto (((continuous_const.mul continuous_id).continuousAt.add hc).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi q)))
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    change q < r at hr
    have h' := hs.2 r (zero_lt_one.trans (hq.trans hr))
    rw [H.above (hq.trans hr),← max_add_add_left] at h'
    exact (le_max_iff.mp h').resolve_left (by
      linarith only [he',mul_pos (sub_pos.mpr hr) (sub_pos.mpr ha)])
  rw [H.above hq] at he
  have hEq : discretePressure h χ q = 1-q := le_antisymm
    ((le_max_right _ _).trans_eq he) (by linarith only [he',hm])
  unfold discretePressure at hEq
  exact (div_eq_one_iff_eq H.pos.ne').mp (mul_left_cancel₀ (sub_ne_zero.mpr hq.ne)
    (hEq.trans (mul_one _).symm))

lemma not_differentiable (hq : 1 < q) (hs : Supports (metricPressure h χ) q a b)
    (he : metricPressure h χ q = 1-q) (ha : a < 1) :
    ¬ DifferentiableAt ℝ (metricPressure h χ) q := by
  intro hd
  have h₁ : IsLocalMin (fun t => a*t+metricPressure h χ t) q := by
    filter_upwards [eventually_gt_nhds (zero_lt_one.trans hq)] with t ht
    exact hs.1.le.trans (hs.2 t ht)
  have h₂ : IsLocalMin (fun t => metricPressure h χ t+t) q := by
    filter_upwards [eventually_gt_nhds hq] with t ht
    change metricPressure h χ q + q ≤ metricPressure h χ t + t
    rw [he,H.above ht]
    linarith only [le_max_left (1-t) (discretePressure h χ t)]
  have h3 := h₁.hasDerivAt_eq_zero (((hasDerivAt_id' q).const_mul a).add hd.hasDerivAt)
  have h4 := h₂.hasDerivAt_eq_zero (hd.hasDerivAt.add (hasDerivAt_id' q))
  linarith

lemma alternatives (hq : 0 < q) (hs : Supports (metricPressure h χ) q a b) :
    admissible h χ a b ∨ (a = 1 ∧ b = 1 ∧ χ ≤ h 1) ∨
      (1 < q ∧ h (ENNReal.ofReal q) = χ ∧ χ < h 1 ∧ a < 1 ∧ b = a*q+(1-q) ∧
        ¬ DifferentiableAt ℝ (metricPressure h χ) q) := by
  by_cases hn : admissible h χ a b
  · exact Or.inl hn
  have hh := lt_of_not_ge (fun h' => hn (H.support_below h' hs))
  have he : metricPressure h χ q = 1-q := by
    rcases le_or_gt q 1 with hu|hu
    · rw [metricPressure,H.low_full hh.le hq.le hu,mul_one]
    refine le_antisymm (le_of_not_gt fun he => hn (H.strict_contact hu hs he)) ?_
    rw [H.above hu]; exact le_max_left _ _
  have he' := hs.1.symm
  rw [he] at he'
  have ha : a ≤ 1 := le_of_mul_le_mul_right (by
    linarith only [he',(H.support_range hs).2] : a*q ≤ 1*q) hq
  rcases ha.eq_or_lt with ha|ha
  · exact Or.inr (Or.inl ⟨ha,by rw [ha] at he'; linarith,hh.le⟩)
  obtain ⟨t,ht,ht',_⟩ := H.bound_violation hs.2 hn
  have htq : t ≤ q := le_of_not_gt fun hlt => by
    linarith only [he',ht',mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ha)]
  have hq' := ht.trans_le htq
  exact Or.inr (Or.inr ⟨hq',H.equal_at_corner hq' hs he ha,hh,ha,he',
    H.not_differentiable hq' hs he ha⟩)

end RegularProfile

end
end Astra.Multifractal
