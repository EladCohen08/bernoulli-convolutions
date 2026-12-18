import Renyi.CWeights
import Astra.Plancherel

/-! # Testing a square-integrable density on a set of finite length -/
open Real MeasureTheory FourierTransform
open scoped ENNReal
namespace Astra.Regularity
open Renyi (density density_int HasDensityIn)
noncomputable section

variable {f g : ℝ → ℂ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Set ℝ}

lemma parseval (hf : Integrable f) (hg : Integrable g) (hf' : MemLp f 2)
    (hg' : MemLp g 2) :
    ∫ x, inner ℂ (g x) (f x) = ∫ t, inner ℂ (𝓕 g t) (𝓕 f t) := by
  have hx := Lp.inner_fourier_eq (hg'.toLp g) (hf'.toLp f)
  rw [L2.inner_def,L2.inner_def] at hx
  refine Eq.trans ?_ (hx.symm.trans ?_) <;> apply integral_congr_ae
  · filter_upwards [hf'.coeFn_toLp,hg'.coeFn_toLp] with x h1 h2
    rw [h1,h2]
  filter_upwards [Analysis.classical_ae hf hf',Analysis.classical_ae hg hg'] with t h1 h2
  rw [h1,h2]

def waveOf (S : Set ℝ) : ℝ → ℂ := S.indicator (fun _ => (1:ℂ))

lemma test_fourier (hS : MeasurableSet S) (hv : volume S ≠ ∞) :
    (∀ x, ‖𝓕 (waveOf S) x‖ ≤ volume.real S) ∧
    Integrable (fun x => ‖𝓕 (waveOf S) x‖^2) ∧
    (∫ x, ‖𝓕 (waveOf S) x‖^2) = volume.real S := by
  have hi : Integrable (waveOf S) := (integrable_indicator_iff hS).mpr (integrableOn_const hv)
  have hl : MemLp (waveOf S) 2 :=
    memLp_indicator_const _ hS.nullMeasurableSet _ (Or.inr hv)
  obtain ⟨hint,he⟩ := Analysis.energy hi hl
  have hn (x : ℝ) : ‖waveOf S x‖ = S.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ S <;> simp [waveOf,hx]
  have hn' (x : ℝ) : ‖waveOf S x‖^2 = S.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ S <;> simp [waveOf,hx]
  refine ⟨fun t => (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_,hint,he.trans ?_⟩
  · simp_rw [hn]
    exact integral_indicator_one hS
  simp_rw [hn']
  exact integral_indicator_one hS

lemma set_fourier (hf : HasDensityIn μ 2) (hS : MeasurableSet S) (hv : volume S ≠ ∞) :
    (μ.real S:ℂ) = ∫ t, inner ℂ (𝓕 (waveOf S) t) (coeff μ t) := by
  have hi : Integrable (waveOf S) := (integrable_indicator_iff hS).mpr (integrableOn_const hv)
  have hl : MemLp (waveOf S) 2 :=
    memLp_indicator_const _ hS.nullMeasurableSet _ (Or.inr hv)
  have hd : MemLp (density μ) 2 := by simpa using hf.2
  rw [← density_transform hf.1]
  refine Eq.trans ?_ (parseval (f := fun x => (density μ x:ℂ)) (density_int μ).ofReal hi hd.ofReal hl)
  rw [← Measure.setIntegral_toReal_rnDeriv hf.1,← integral_indicator hS,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [waveOf,hx,density,RCLike.inner_apply]

end
end Astra.Regularity
