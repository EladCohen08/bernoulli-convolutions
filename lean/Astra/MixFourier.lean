import Astra.Signal
import Astra.CutoffTail

/-! # Fourier multipliers of translated averages -/
open MeasureTheory Filter Real FourierTransform
namespace Astra.Analysis
noncomputable section
open Astra.Information

def hat (f : ℝ → ℝ) := 𝓕 (cx f)

theorem hat_eq (f : ℝ → ℝ) (t : ℝ) :
    hat f t = ∫ x, wave (-t) x * (f x : ℂ) := by
  unfold hat cx
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,wave]
  ring_nf

lemma wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_scale (t x y : ℝ) : wave t (x*y) = wave (x*t) y := by
  unfold wave
  ring_nf

lemma hat_translate (f : ℝ → ℝ) (t a : ℝ) :
    hat (fun x => f (x-a)) t = wave (-t) a * hat f t := by
  rw [hat_eq,hat_eq,← integral_const_mul,← integral_sub_right_eq_self
    (fun y => wave (-t) a * (wave (-t) y * (f y : ℂ))) a]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,← wave_add,add_sub_cancel]

variable {μ : Measure ℝ} [SFinite μ] {f g w : ℝ → ℝ}

theorem hat_mix (hf : Signal f) (hw : Integrable w μ) (s t : ℝ) :
    hat (mix μ w s f) t = (∫ y, wave (-t) (s*y) * (w y : ℂ) ∂μ) * hat f t := by
  let G := fun y x => wave (-t) x * ((w y * f (x-s*y) : ℝ) : ℂ)
  have hi : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine (mix_prod hf hw s).ofReal (𝕜 := ℂ) |>.bdd_mul (f := fun p : ℝ × ℝ => wave (-t) p.2)
      (by unfold wave; fun_prop) (c := 1) ?_
    exact Eventually.of_forall fun p => (wave_norm _ _).le
  rw [hat_eq]
  simp only [mix,← integral_complex_ofReal,← integral_const_mul]
  rw [← integral_integral_swap (f := G) hi,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  have he (x) : G y x = (w y : ℂ) * (wave (-t) x * (f (x-s*y) : ℂ)) := by
    unfold G
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, ← hat_eq (fun x => f (x-s*y)), hat_translate]
  ring

theorem hat_sub (hf : Signal f) (hg : Signal g) (t : ℝ) :
    hat (f-g) t = hat f t - hat g t := by
  simp only [hat_eq,Pi.sub_apply,Complex.ofReal_sub,mul_sub]
  exact integral_sub (wave_integrable _ hf.int.ofReal) (wave_integrable _ hg.int.ofReal)

theorem hat_phi (t : ℝ) : hat phi t = cutoff t := by
  have he : cx phi = (𝓕⁻ cutoff : SchwartzMap ℝ ℂ) := funext phi_real
  rw [hat,he,← SchwartzMap.fourier_coe,fourier_fourierInv_eq]

theorem hat_smooth (hf : Signal f) (s t : ℝ) :
    hat (mix volume phi s f) t = cutoff (s*t) * hat f t := by
  rw [hat_mix hf phi_int,← hat_phi,hat_eq phi]
  simp_rw [wave_scale (-t) s, mul_neg]

theorem hat_tail [IsProbabilityMeasure μ] (hf : Signal f) (s t : ℝ) :
    hat (mix μ 1 s f) t = charFun μ (-2*π*s*t) * hat f t := by
  rw [hat_mix hf (show Integrable (1 : ℝ → ℝ) μ from integrable_const 1),charFun_apply_real]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.one_apply,Complex.ofReal_one,mul_one,wave]
  push_cast
  ring_nf

end
end Astra.Analysis
#print axioms Astra.Analysis.hat_mix
