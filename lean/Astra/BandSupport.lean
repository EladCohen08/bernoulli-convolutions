import Astra.LocalSum

/-! # The dyadic difference has no low frequencies -/
open MeasureTheory Real FourierTransform
namespace Astra.Analysis
open Astra.Information
noncomputable section

variable {F : TestLaw} {r : ℝ} {u : ℝ → ℝ}

lemma signal_smear (hF : Atomic F) (hr : 0 < r) (hu : Continuous u) (hi : Integrable u)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ t, |u t| ≤ M * bell t ^ 2) :
    Signal (smear F u r) := by
  refine ⟨(smear_cont _ hF hu _).measurable, (smear_integral hF hi hr).1,
    r⁻¹ * (M * F 1),smear_bound hF hr ?_⟩
  intro t
  exact (ht t).trans (mul_le_of_le_one_right hM (pow_le_one₀ (bell_pos _).le (bell_le _)))

lemma signal_phi (hF : Atomic F) (hr : 0 < r) : Signal (smear F phi r) := by
  obtain ⟨_,hM,ht⟩ := phi_tail
  exact signal_smear hF hr phi_cont phi_int hM.le ht

lemma signal_psi (hF : Atomic F) (hr : 0 < r) : Signal (smear F psi r) := by
  obtain ⟨_,hM,_,ht⟩ := psi_kernel
  exact signal_smear hF hr psi_cont psi_int hM.le ht

lemma hat_rescale (hr : 0 < r) (u : ℝ → ℝ) (t : ℝ) :
    hat (fun x => r⁻¹ * u (x/r)) t = hat u (r*t) := by
  rw [hat_eq,hat_eq]
  have he (x : ℝ) : wave (-t) x * ((r⁻¹ * u (x/r) : ℝ) : ℂ) =
      r⁻¹ • (wave (-(r*t)) (x/r) * (u (x/r) : ℂ)) := by
    have hw : wave (-(r*t)) (x/r) = wave (-t) x := by
      rw [← mul_neg,← wave_scale,mul_div_cancel₀ _ hr.ne']
    rw [hw,Complex.real_smul,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_smul,Measure.integral_comp_div (fun y => wave (-(r*t)) y * (u y : ℂ)),
    abs_of_pos hr, inv_smul_smul₀ hr.ne']

lemma psi_difference (hF : Atomic F) (r : ℝ) :
    smear F psi r = smear F phi (r/2) - smear F phi r := by
  ext x
  have he := smear_step hF (r/2) 0 x
  rw [show scale (r/2) (0+1) = r by unfold scale; norm_num; ring,
    show scale (r/2) 0 = r/2 by simp [scale]] at he
  exact he

lemma hat_add (f g : ℝ → ℝ) (hf : Signal f) (hg : Signal g) (t : ℝ) :
    hat (f+g) t = hat f t + hat g t := by
  simp only [hat_eq,Pi.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (wave_integrable _ hf.int.ofReal) (wave_integrable _ hg.int.ofReal)

lemma hat_mul (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hat (fun x => a*f x) t = a * hat f t := by
  rw [hat_eq,hat_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  push_cast
  ring

lemma hat_single (hr : 0 < r) (y t : ℝ) :
    hat (smear (atom y) phi r) t = wave (-t) y * cutoff (r*t) := by
  exact (hat_translate (fun x => r⁻¹ * phi (x/r)) t y).trans
    (congrArg _ ((hat_rescale hr phi t).trans (hat_phi _)))

theorem band_support (hF : Atomic F) (hr : 0 < r)
    (t : ℝ) (ht : |r*t| ≤ 1) : hat (smear F psi r) t = 0 := by
  induction hF with
  | zero => simp [smear,hat_eq]
  | point y =>
    rw [psi_difference (.point y),hat_sub (signal_phi (.point y) (by positivity))
      (signal_phi (.point y) hr),hat_single (by positivity), hat_single hr,cutoff_one ht]
    have ht' : |r/2*t| ≤ 1 := by
      rw [div_mul_eq_mul_div,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      linarith
    rw [cutoff_one ht',sub_self]
  | @add F G hf hg ih ih' =>
    have he : smear (F+G) psi r = smear F psi r + smear G psi r := by
      ext x; simp [smear,mul_add]
    rw [he,hat_add _ _ (signal_psi hf hr) (signal_psi hg hr),ih,ih',add_zero]
  | @scale F a _ _ ih =>
    have he : smear (a • F) psi r = fun x => a * smear F psi r x := by
      ext x; simp [smear]; ring
    rw [he,hat_mul,ih,mul_zero]

end
end Astra.Analysis
#print axioms Astra.Analysis.band_support
