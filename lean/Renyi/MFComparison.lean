import Renyi.MFShape

/-! # Where the two pressures agree and where the linear bound is active -/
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

lemma nonnegative (q : ℝ≥0∞) : 0 ≤ transform h χ q := by
  have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  exact le_ciInf fun u => add_nonneg (sub_nonneg.mpr u.property.2)
    (mul_nonneg u.property.1 (div_nonneg (H.nn _) H.pos.le))

lemma cap (q : ℝ≥0∞) : transform h χ q ≤ 1 := by
  simpa using transform_le H.pos H.nn q ⟨0,le_rfl,zero_le_one⟩

lemma identity_bound (q : ℝ≥0∞) : transform h χ q ≤ h q / χ := by
  simpa only [sub_self,one_mul,zero_add,harmonic_one] using
    transform_le H.pos H.nn q ⟨1,zero_le_one,le_rfl⟩

lemma below (hq : q ≤ 1) : metricPressure h χ q ≤ discretePressure h χ q :=
  mul_le_mul_of_nonneg_left (H.identity_bound _) (sub_nonneg.mpr hq)

lemma above (hq : 1 < q) :
    metricPressure h χ q = max (1-q) (discretePressure h χ q) := by
  rw [metricPressure,discretePressure,transform_high hq H.pos
    (fun _ hv hv' => H.anti (zero_le_one.trans hv.le) (zero_le_one.trans hq.le) hv')]
  rcases le_total 1 (h (ENNReal.ofReal q) / χ) with hq'|hq'
  · rw [min_eq_left hq',mul_one,max_eq_left]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hq' (sub_nonpos.mpr hq.le)
  rw [min_eq_right hq',max_eq_right]
  simpa only [mul_one] using mul_le_mul_of_nonpos_left hq' (sub_nonpos.mpr hq.le)

lemma low_full (hh : χ ≤ h 1) (hq : 0 ≤ q) (hu : q ≤ 1) :
    transform h χ (ENNReal.ofReal q) = 1 := by
  have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  refine le_antisymm (H.cap _) (le_ciInf fun u => ?_)
  rcases u.property.1.eq_or_lt with h0|h0
  · rw [← h0]; simp
  rw [harmonic_finite hq h0]
  have hs : χ ≤ h (ENNReal.ofReal (q/(q+(1-q)*u))) := by
    rcases hu.eq_or_lt with rfl|hu
    · simpa using hh
    obtain ⟨hx,hy⟩ := harmonic_below hq hu h0
    have he := H.anti hx (show 1 ∈ Set.Ici (0:ℝ) by simp) hy.le
    simp only [ENNReal.ofReal_one] at he
    exact hh.trans he
  have hn := mul_le_mul_of_nonneg_left ((one_le_div H.pos).mpr hs) h0.le
  linarith only [hn]

lemma shannon_large (ht : 1 ≤ t) (h' : χ ≤ h (ENNReal.ofReal t)) : χ ≤ h 1 := by
  have he := H.anti (show 1 ∈ Set.Ici (0:ℝ) by simp) (zero_le_one.trans ht) ht
  simp only [ENNReal.ofReal_one] at he
  exact h'.trans he

lemma subcritical (hs : h 1 ≤ χ) (t : ℝ) :
    metricPressure h χ t ≤ discretePressure h χ t := by
  rcases le_or_gt t 1 with ht|ht
  · exact H.below ht
  rw [H.above ht,max_le_iff]
  refine ⟨?_,le_rfl⟩
  have he := H.anti (show 1 ∈ Set.Ici (0:ℝ) by simp) (zero_le_one.trans ht.le) ht.le
  simp only [ENNReal.ofReal_one] at he
  exact (mul_one (1-t)).symm.le.trans
    (mul_le_mul_of_nonpos_left ((div_le_one H.pos).mpr (he.trans hs)) (sub_nonpos.mpr ht.le))

end RegularProfile

end
end Astra.Multifractal
