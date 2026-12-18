import Renyi.CKernel
import Renyi.CInversion

/-! # Uniform logarithmic regularity from absolute Fourier moments -/
open Real MeasureTheory Filter FourierTransform
namespace Astra.Regularity
noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma RapidFourier.integrable (h : RapidFourier μ) : Integrable (charFun μ) := by
  refine (h 0).mono' continuous_charFun.aestronglyMeasurable ?_
  exact ae_of_all _ fun _ => by simp

def term (μ : Measure ℝ) (x t : ℝ) := wave (-2*π*t) (-x) * coeff μ t

lemma term_int (h : RapidFourier μ) (x : ℝ) : Integrable (term μ x) := by
  have hm : Continuous (term μ x) := by
    unfold term wave coeff
    exact (by fun_prop : Continuous (fun t => Complex.exp
      (((-2*π*t*(-x):ℝ):ℂ) * Complex.I))).mul (continuous_charFun.comp (by fun_prop))
  refine (coeff_int h.integrable).norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [term,norm_mul,unit_wave,one_mul]

lemma canonical_eq (μ : Measure ℝ) (x : ℝ) :
    canonical μ x = (∫ t, term μ x t).re := by
  rw [canonical,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  rfl

lemma RapidFourier.modulus (h : RapidFourier μ) : RapidModulus (canonical μ) := by
  intro k
  let B (t : ℝ) := kernelC k * (cost k (-2*π*t) * ‖coeff μ t‖)
  have hB : Integrable B := ((h k).comp_mul_left' (show -2*π ≠ 0 by positivity)).const_mul _
  refine ⟨|∫ t, B t|+1,by positivity,fun x y R hr he => ?_⟩
  have ha : |-x - -y| ≤ exp (-R) := by rwa [neg_sub_neg,abs_sub_comm]
  rw [canonical_eq,canonical_eq,← Complex.sub_re,← integral_sub (term_int h x) (term_int h y)]
  have hp : 0 ≤ (1+R)^k := by positivity
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_integral_norm _)) hp).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono (((term_int h x).sub (term_int h y)).norm.const_mul _) hB ?_).trans
    (le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one))
  intro t
  dsimp only [Pi.sub_apply,term,B]
  rw [← sub_mul,norm_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wave_diff _ _ _ _ _ hr ha) (norm_nonneg _)

lemma continuous_density_of_ae {f : ℝ → ℝ} (ha : μ ≪ volume)
    (hf : Continuous f) (he : f =ᵐ[volume] Renyi.density μ) :
    ContinuousDensity μ f := by
  have hn : (fun x => max 0 (f x)) = f := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ (continuous_const.max hf) hf
    filter_upwards [he] with x hx
    exact max_eq_right ((Renyi.density_nn _ _).trans_eq hx.symm)
  refine ⟨hf,fun x => le_trans (le_max_left _ _) (congrFun hn x).le,?_⟩
  refine (μ.withDensity_rnDeriv_eq volume ha).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [he,μ.rnDeriv_lt_top volume] with x hx ht
  rw [hx,Renyi.density,ENNReal.ofReal_toReal ht.ne]

theorem RapidFourier.density (h : RapidFourier μ) (ha : μ ≪ volume) : RapidDensity μ := by
  obtain ⟨hc,he⟩ := continuous_version ha h.integrable
  refine ⟨_,continuous_density_of_ae ha hc he,⟨∫ t, ‖coeff μ t‖,fun x => ?_⟩,h.modulus⟩
  rw [canonical,Real.fourierInv_eq_fourier_neg]
  exact (Complex.re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)

end
end Astra.Regularity
#print axioms Astra.Regularity.RapidFourier.density
