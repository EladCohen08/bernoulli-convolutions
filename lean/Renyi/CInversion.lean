import Renyi.SqReal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fourier inversion for a continuous representative of a density -/
open Real MeasureTheory Filter FourierTransform
open scoped SchwartzMap
namespace Astra.Regularity
open Renyi (density density_int)
noncomputable section

variable {f g : ℝ → ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma flip_integral (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x • g x = ∫ x, f x • 𝓕 g x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner hf hg

lemma flip_inverse (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕⁻ f x • g x = ∫ x, f x • 𝓕⁻ g x := by
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
    continuous_fourierChar (show Continuous (fun x : ℝ × ℝ => -inner ℝ x.1 x.2) from
      continuous_inner.neg) hf hg
  rw [show (-innerₗ ℝ).flip = -(innerₗ ℝ) from
    congrArg Neg.neg (flip_innerₗ ℝ)] at hh
  exact hh

lemma inverse_continuous (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (by simpa only [Function.comp_def] using hf.comp_neg)

lemma inversion_ae (hf : Integrable f) (hg : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq (inverse_continuous hg).locallyIntegrable
    hf.locallyIntegrable ?_
  intro u hu hv
  have hv' : HasCompactSupport (fun x => (u x : ℂ)) :=
    hv.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hu' := Complex.ofRealCLM.contDiff.comp hu
  let U : 𝓢(ℝ,ℂ) := hv'.toSchwartzMap hu'
  have h (x : ℝ) (z : ℂ) : u x • z = z • U x := by
    change u x • z = z * (u x : ℂ)
    rw [Complex.real_smul,mul_comm]
  simp_rw [h]
  rw [flip_inverse hg U.integrable,← SchwartzMap.fourierInv_coe,flip_integral hf
    (𝓕⁻ U).integrable,← SchwartzMap.fourier_coe,fourier_fourierInv_eq]

def coeff (μ : Measure ℝ) (t : ℝ) := charFun μ (-2*π*t)
def canonical (μ : Measure ℝ) (x : ℝ) := (𝓕⁻ (coeff μ) x).re

lemma density_transform (ha : μ ≪ volume) :
    𝓕 (fun x => (density μ x : ℂ)) = coeff μ := by
  funext t
  rw [fourier_real_eq_integral_exp_smul,coeff,charFun_apply_real,← integral_rnDeriv_smul ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul,Complex.real_smul,density,show -2*π*x*t = -2*π*t*x by ring,
    Complex.ofReal_mul,mul_comm (Complex.exp _)]

omit [IsFiniteMeasure μ] in
lemma coeff_int (h : Integrable (charFun μ)) : Integrable (coeff μ) :=
  (integrable_comp_mul_left_iff _ (show -2*π ≠ 0 by positivity)).mpr h

theorem continuous_version (ha : μ ≪ volume) (h : Integrable (charFun μ)) :
    Continuous (canonical μ) ∧ canonical μ =ᵐ[volume] density μ := by
  have hc := coeff_int h
  refine ⟨Complex.continuous_re.comp (inverse_continuous hc),?_⟩
  have hi := (density_int μ).ofReal (𝕜 := ℂ)
  rw [← density_transform ha] at hc
  unfold canonical
  rw [← density_transform ha]
  filter_upwards [inversion_ae hi hc] with x hx
  exact congrArg Complex.re hx

end
end Astra.Regularity
