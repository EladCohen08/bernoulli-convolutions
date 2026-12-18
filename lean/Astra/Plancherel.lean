import Mathlib

/-! # The Fourier integral and Plancherel on the real line

The L² transform agrees almost everywhere with the ordinary Fourier
integral on L¹ ∩ L². Use the action on smooth compactly supported tests
to connect the two representations.
-/
open Real MeasureTheory FourierTransform
open scoped SchwartzMap
namespace Astra.Analysis
noncomputable section

variable {f g : ℝ → ℂ}

theorem integral_transform (hf : Integrable f) (hg : Integrable g) :
    (∫ t, 𝓕 f t * g t) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner hf hg

theorem classical_ae (hf : Integrable f) (h2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] ⇑((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    (Lp.memLp _ |>.locallyIntegrable (by norm_num))
  intro u hu hs
  let v : 𝓢(ℝ,ℂ) := (hs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)
  have he := congrArg (fun T : 𝓢'(ℝ,ℂ) => T v) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  simp only [Complex.real_smul]
  change (∫ x, v x * 𝓕 f x) = ∫ x, v x * (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x
  simp only [smul_eq_mul] at he
  rw [← he, ← integral_transform v.integrable hf]
  apply integral_congr_ae
  filter_upwards [h2.coeFn_toLp] with x hx
  rw [hx,SchwartzMap.fourier_coe]

theorem energy (hf : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun t => ‖𝓕 f t‖^2) ∧
      (∫ t, ‖𝓕 f t‖^2) = ∫ x, ‖f x‖^2 := by
  have he := classical_ae hf h2
  have hm : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq he.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm,?_⟩
  have hx := Lp.inner_fourier_eq (h2.toLp f) (h2.toLp f)
  rw [L2.inner_def,L2.inner_def] at hx
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  refine Eq.trans ?_ (hx.trans ?_) <;> apply integral_congr_ae
  · filter_upwards [he] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  filter_upwards [h2.coeFn_toLp] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

theorem multiplier {δ : ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf2 : MemLp f 2) (hg2 : MemLp g 2)
    (h : ∀ t, ‖𝓕 g t‖ ≤ δ * ‖𝓕 f t‖) :
    (∫ x, ‖g x‖^2) ≤ δ^2 * ∫ x, ‖f x‖^2 := by
  obtain ⟨hi,he⟩ := energy hf hf2
  obtain ⟨hi',he'⟩ := energy hg hg2
  rw [← he,← he',← integral_const_mul]
  refine integral_mono hi' (hi.const_mul _) fun t => ?_
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h t) 2

end
end Astra.Analysis
#print axioms Astra.Analysis.multiplier
