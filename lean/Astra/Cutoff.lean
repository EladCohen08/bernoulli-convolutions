import Astra.BandPrefix
import Astra.Transfer

/-! # A concrete mass-one smoothing kernel with an annular difference

The multiplier equals one on [-1,1] and vanishes outside [-2,2].
Its inverse Fourier transform is real because the multiplier is even.
-/
open FourierTransform MeasureTheory Real
open scoped SchwartzMap ComplexConjugate
namespace Astra.Information
noncomputable section

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def cutoff : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

lemma cutoff_value (x : ℝ) : cutoff x = (bump x : ℂ) := rfl

lemma cutoff_one {t : ℝ} (ht : |t| ≤ 1) : cutoff t = 1 := by
  rw [cutoff_value, bump.one_of_mem_closedBall,Complex.ofReal_one]
  rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]

lemma cutoff_zero {t : ℝ} (ht : 2 ≤ |t|) : cutoff t = 0 := by
  rw [cutoff_value, bump.zero_of_le_dist,Complex.ofReal_zero]
  rwa [dist_zero_right,Real.norm_eq_abs]

def phi (x : ℝ) : ℝ := ((𝓕⁻ cutoff) x).re

lemma inverse_wave (x : ℝ) :
    (𝓕⁻ cutoff) x = ∫ t, wave x t * cutoff t := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with t
  simp only [wave,smul_eq_mul,show inner ℝ t x = x * t from rfl]
  ring_nf

lemma phi_real (x : ℝ) : (phi x : ℂ) = (𝓕⁻ cutoff) x := by
  apply Complex.conj_eq_iff_re.mp
  rw [inverse_wave,← integral_conj,← integral_neg_eq_self (fun t => wave x t * cutoff t)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [cutoff_value,bump.neg,map_mul,Complex.conj_ofReal,wave,← Complex.exp_conj,
    Complex.conj_I]
  push_cast
  ring_nf

theorem phi_mass : (∫ x, phi x) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_one]
  simp_rw [phi_real]
  have h := congrArg (fun f : 𝓢(ℝ,ℂ) => f 0) (fourier_fourierInv_eq (F := 𝓢(ℝ,ℂ)) cutoff)
  change (𝓕 (𝓕⁻ cutoff)) 0 = cutoff 0 at h
  rw [SchwartzMap.fourier_coe,Real.fourier_eq',cutoff_one (by norm_num)] at h
  simpa using h

theorem phi_cont : Continuous phi := Complex.continuous_re.comp (𝓕⁻ cutoff).continuous

theorem phi_int : Integrable phi := (𝓕⁻ cutoff).integrable.re

def psi (x : ℝ) := 2 * phi (2*x) - phi x

def spectrum (t : ℝ) := cutoff (t/2) - cutoff t

lemma spectrum_int : Integrable spectrum :=
  ((integrable_comp_div_iff _ (by norm_num : (2:ℝ) ≠ 0)).mpr cutoff.integrable).sub
    cutoff.integrable

lemma spectrum_support (t : ℝ) (ht : spectrum t ≠ 0) : |t| ∈ Set.Icc (1/2:ℝ) 16 := by
  have he : |t/2| = |t|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold spectrum at ht
  constructor
  · by_contra! h
    exact ht (sub_eq_zero.mpr ((cutoff_one (by rw [he]; linarith)).trans (cutoff_one (by linarith)).symm))
  by_contra! h
  exact ht (sub_eq_zero.mpr ((cutoff_zero (by rw [he]; linarith)).trans (cutoff_zero (by linarith)).symm))

lemma psi_inverse (x : ℝ) : (psi x : ℂ) = ∫ t, wave x t * spectrum t := by
  have h := Measure.integral_comp_div (fun t => wave (2*x) t * cutoff t) 2
  have he (t : ℝ) : wave (2*x) (t/2) = wave x t := by unfold wave; ring_nf
  simp only [he, Complex.real_smul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  unfold psi spectrum
  push_cast
  simp_rw [phi_real,inverse_wave,mul_sub]
  rw [integral_sub (wave_integrable _ ((integrable_comp_div_iff _ (by norm_num :
    (2:ℝ) ≠ 0)).mpr cutoff.integrable)) (wave_integrable _ cutoff.integrable),h]
  norm_num

end
end Astra.Information
#print axioms Astra.Information.phi_mass
#print axioms Astra.Information.psi_inverse
