import Renyi.MFTypical

/-! # Supporting lines at orders where the ambient bound is inactive -/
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

lemma bounds_range (hs : ∀ t : ℝ, 0 < t → b ≤ a*t + metricPressure h χ t) : 0 ≤ a ∧ b ≤ 1 := by
  constructor
  · by_contra! ha
    obtain ⟨s,hs'⟩ := exists_gt (max 1 (b/a))
    have ht := (le_max_left _ _).trans_lt hs'
    have hz := (div_lt_iff_of_neg ha).mp ((le_max_right _ _).trans_lt hs')
    have h1 := hs s (zero_lt_one.trans ht)
    have h2 : metricPressure h χ s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (H.nonnegative _)
    linarith
  have ht : Tendsto (fun s : ℝ => a*s+(1-s)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero,sub_zero,zero_add] using
      ((show Continuous (fun s : ℝ => a*s+(1-s)) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with s hp hu
  apply (hs s hp).trans
  exact add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr hu.le) (H.cap _))

lemma support_range (hs : Supports (metricPressure h χ) q a b) : 0 ≤ a ∧ b ≤ 1 :=
  H.bounds_range hs.2

lemma support_below (hh : h 1 ≤ χ) (hs : Supports (metricPressure h χ) q a b) :
    admissible h χ a b :=
  ⟨(H.support_range hs).1,(H.support_range hs).2,fun t ht =>
    (hs.2 t ht).trans (add_le_add le_rfl (H.subcritical hh _))⟩

lemma strict_contact (hq : 1 < q) (hs : Supports (metricPressure h χ) q a b)
    (he : 1-q < metricPressure h χ q) : admissible h χ a b := by
  refine ⟨(H.support_range hs).1,(H.support_range hs).2,?_⟩
  intro t ht
  change b ≤ a*t + discretePressure h χ t
  have hq' : a*q + discretePressure h χ q ≤ b := by
    rw [← hs.1,H.above hq]
    exact add_le_add le_rfl (le_max_right _ _)
  let r := fun u : ℝ => (1-u)*q + u*t
  have h1 : ∀ᶠ u in 𝓝 (0:ℝ), 1 < r u :=
    ((show Continuous r by unfold r; fun_prop).tendsto 0).eventually
      (eventually_gt_nhds (by simpa [r] using hq : 1 < r 0))
  have h2 : ∀ᶠ u in 𝓝 (0:ℝ), a*r u + (1-r u) < b :=
    ((show Continuous (fun u => a*r u+(1-r u)) by unfold r; fun_prop).tendsto 0).eventually
      (eventually_lt_nhds (by simp only [r,sub_zero,one_mul,zero_mul,add_zero]; linarith [hs.1]))
  obtain ⟨u,hu,hu',hu1,hu2⟩ := ((eventually_lt_nhds zero_lt_one).and (h1.and h2)).exists_gt
  have h3 := hs.2 (r u) (zero_lt_one.trans hu1)
  rw [H.above hu1,← max_add_add_left] at h3
  have h4 := (le_max_iff.mp h3).resolve_left hu2.not_ge
  have h5 := H.convex.2 (show q ∈ Set.Ici (0:ℝ) from (zero_lt_one.trans hq).le)
    ht.le (sub_nonneg.mpr hu'.le) hu.le (sub_add_cancel 1 u)
  simp only [smul_eq_mul] at h5
  change discretePressure h χ (r u) ≤ _ at h5
  have h6 := mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr hu'.le)
  apply le_of_mul_le_mul_left _ hu
  have hr : a*r u = (1-u)*(a*q)+u*(a*t) := by unfold r; ring
  rw [hr] at h4
  linarith only [h4,h5,h6]

end RegularProfile

end
end Astra.Multifractal
