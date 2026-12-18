import Renyi.CTest
import Renyi.CYoung

/-! # A restricted inverse Fourier inequality and decay of density tails -/
open Real Filter Topology MeasureTheory FourierTransform
open scoped ENNReal
namespace Astra.Regularity
open Renyi (HasDensityIn density F high density_nn)
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}

def momentCost (μ : Measure ℝ) (s : ℝ) :=
  (∫ t, ‖coeff μ t‖ ^ s) + 1

lemma momentCost_pos (μ : Measure ℝ) (s : ℝ) : 0 < momentCost μ s :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun _ => by positivity) zero_lt_one

lemma weak_inverse (hf : HasDensityIn μ 2)
    (hs : 1 < s) (hs' : s ≤ 2) (h : Integrable (fun t => ‖coeff μ t‖^s))
    {S : Set ℝ} (hS : MeasurableSet S) (hv : volume S ≠ ∞) :
    μ.real S ≤ (volume.real S)^(s⁻¹)*momentCost μ s := by
  have hv' : 0 ≤ volume.real S := measureReal_nonneg
  rcases hv'.eq_or_lt with he|he
  · have hz : volume S = 0 := (ENNReal.toReal_eq_zero_iff _).mp he.symm |>.resolve_right hv
    rw [measureReal_def, hf.1 hz, ENNReal.toReal_zero]
    exact mul_nonneg (Real.rpow_nonneg hv' _) (momentCost_pos _ _).le
  obtain ⟨hb,hi,hj⟩ := test_fourier hS hv
  have hx := norm_integral_le_integral_norm
    (μ := volume) (fun t => inner ℂ (𝓕 (waveOf S) t) (coeff μ t))
  rw [← set_fourier hf hS hv,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] at hx
  refine hx.trans ?_
  have H := (h.add (hi.div_const (volume.real S))).const_mul ((volume.real S)^s⁻¹)
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) H ?_).trans_eq ?_
  · filter_upwards with t
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact scaled_young (norm_nonneg _) (hb t) he hs.le hs'
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add h (hi.div_const _),integral_div,hj,div_self he.ne']
  rfl

theorem weak_tail (hf : HasDensityIn μ 2)
    (hs : 1 < s) (hs' : s ≤ 2) (h : Integrable (fun t => ‖coeff μ t‖^s))
    {b : ℝ} (hb : 0 < b) :
    b * (F μ b)^(s-1) ≤ (momentCost μ s)^s := by
  have hM := momentCost_pos μ s
  have hs0 := zero_lt_one.trans hs
  have hv : volume (high μ b) ≠ ∞ := ((Renyi.density_int μ).measure_gt_lt_top hb).ne
  have hv0 : 0 ≤ volume.real (high μ b) := measureReal_nonneg
  have hw := weak_inverse hf hs hs' h (Renyi.high_meas μ b) hv
  have hh : b * volume.real (high μ b) ≤ F μ b :=
    Renyi.density_lower hf.1 (Renyi.high_meas _ _) hv (Set.Subset.refl _)
  have hu := Real.rpow_le_rpow (Renyi.F_nn μ b) hw hs0.le
  rw [Real.mul_rpow (by positivity) hM.le,Real.rpow_inv_rpow hv0 hs0.ne'] at hu
  rcases (Renyi.F_nn μ b).eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (sub_pos.mpr hs).ne',mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ he
  change F μ b ^ s ≤ _ at hu
  have ht : F μ b * F μ b ^ (s-1) = F μ b ^ s := by
    rw [mul_comm,← Real.rpow_add_one he.ne',sub_add_cancel]
  rw [mul_left_comm,ht]
  exact (mul_le_mul_of_nonneg_left hu hb.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity))

end
end Astra.Regularity
#print axioms Astra.Regularity.weak_tail
