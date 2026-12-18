import Renyi.MFSharp

/-! # An obstruction to the discrete bound forces contact at a finite order -/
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

lemma ambient_lower (hh : χ ≤ h 1) (ht : 0 < t) :
    1-t ≤ metricPressure h χ t := by
  rcases le_or_gt t 1 with hu|hu
  · rw [metricPressure,H.low_full hh ht.le hu,mul_one]
  rw [H.above hu]
  exact le_max_left _ _

lemma rises {r : ℝ} (ht : 0 < t) (hr : t < r) (hq : r < q)
    (he : a*t + discretePressure h χ t < a*r + discretePressure h χ r) :
    a*r + discretePressure h χ r ≤ a*q + discretePressure h χ q := by
  have hx := H.convex.slope_mono_adjacent ht.le (ht.trans (hr.trans hq)).le hr hq
  have hl : -a < (discretePressure h χ r-discretePressure h χ t)/(r-t) :=
    (lt_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith)
  have hk := (lt_div_iff₀ (sub_pos.mpr hq)).mp (hl.trans_le hx)
  linarith

lemma finite_contact (hb : Boundary (metricPressure h χ) a b) (hh : χ ≤ h 1)
    (ha : a < 1) (ht : 1 < t) (ht' : a*t + discretePressure h χ t < b)
    (htq : t ≤ q) (he : a*q + (1-q) = b) :
    Supports (metricPressure h χ) q a b := by
  have hq := ht.trans_le htq
  refine ⟨le_antisymm ?_ (hb.bound q (zero_lt_one.trans hq)),hb.bound⟩
  rw [H.above hq,← max_add_add_left]
  refine max_le he.le ?_
  by_contra! hgt
  have hlt : t < q := lt_of_le_of_ne htq (fun hh => by subst q; exact ht'.not_ge hgt.le)
  have hc := H.convex.continuousOn_interior
  rw [interior_Ici] at hc
  have hm : ContinuousAt (fun y => a*y+discretePressure h χ y) q :=
    (continuous_const.mul continuous_id).continuousAt.add
      (hc.continuousAt (isOpen_Ioi.mem_nhds (zero_lt_one.trans hq)))
  obtain ⟨r,hr,htr,hg⟩ := ((eventually_gt_nhds hlt).and
    (hm.eventually (eventually_gt_nhds hgt))).exists_lt
  have hgr : b < a*r + (1-r) := by
    linarith only [he,mul_pos (sub_pos.mpr hr) (sub_pos.mpr ha)]
  obtain ⟨v,hv,hv'⟩ := hb.near _ (lt_min hgr hg)
  rcases le_or_gt v r with hv0 | hv0
  · have h0 := H.ambient_lower hh hv
    linarith only [hv'.trans_le (min_le_left _ _), h0,
      mul_nonneg (sub_nonneg.mpr hv0) (sub_pos.mpr ha).le]
  have hrise := H.rises (zero_lt_one.trans ht) htr hv0 (ht'.trans hg)
  have he' := hv'.trans_le (min_le_right _ _)
  rw [H.above (ht.trans (htr.trans hv0))] at he'
  exact he'.not_ge (hrise.trans (add_le_add le_rfl (le_max_right _ _)))

theorem boundary_alternatives (hb : Boundary (metricPressure h χ) a b) :
    admissible h χ a b ∨ (a = 1 ∧ b = 1 ∧ χ ≤ h 1) ∨
      ∃ q : ℝ, 1 < q ∧ Supports (metricPressure h χ) q a b := by
  by_cases hn : admissible h χ a b
  · exact Or.inl hn
  obtain ⟨ha,hb1⟩ := H.bounds_range hb.bound
  have hh : χ ≤ h 1 := le_of_not_gt fun h' =>
    hn ⟨ha,hb1,fun t ht => (hb.bound t ht).trans (add_le_add le_rfl (H.subcritical h'.le t))⟩
  have h1 : a ≤ 1 := by
    by_contra! hx
    obtain ⟨t,ht,h⟩ := hb.sharp 1 hx
    linarith only [h,H.ambient_lower hh ht,hb1]
  rcases h1.eq_or_lt with he | h1
  · refine Or.inr (Or.inl ⟨he,le_antisymm hb1 (le_of_not_gt ?_),hh⟩)
    intro he'
    obtain ⟨t,ht,h⟩ := hb.near 1 he'
    rw [he] at h
    linarith only [h,H.ambient_lower hh ht]
  obtain ⟨t,ht,ht',hv⟩ := H.bound_violation hb.bound hn
  let q := (1-b)/(1-a)
  have hq : t ≤ q := (le_div_iff₀ (sub_pos.mpr h1)).mpr (by linarith)
  have he : a*q+(1-q) = b := by
    have hz : q*(1-a) = 1-b := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
    linarith
  exact Or.inr (Or.inr ⟨q,ht.trans_le hq,H.finite_contact hb hh h1 ht hv hq he⟩)

end RegularProfile

end
end Astra.Multifractal
