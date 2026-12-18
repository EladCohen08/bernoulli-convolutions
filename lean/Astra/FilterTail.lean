import Astra.MixFourier

/-! # The unused digits as a Fourier multiplier

Subtract the low frequencies using the cutoff at scale 2r. This leaves
the original band unchanged. The procedure applies after clipping, so
the clipped pieces themselves need no spectral support.
-/
open MeasureTheory Real FourierTransform
namespace Astra.Analysis
noncomputable section
open Astra.Information

def high (μ : Measure ℝ) (H r : ℝ) (f : ℝ → ℝ) :=
  mix μ 1 H (f - mix volume phi (2*r) f)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}

lemma signal_high (hf : Signal f) (H r : ℝ) : Signal (high μ H r f) :=
  signal_mix (hf.sub (signal_mix hf phi_int phi_cont.measurable _))
    (integrable_const _) measurable_const _

lemma high_mass (hf : Signal f) (H r : ℝ) :
    mass (high μ H r f) ≤ (1 + mass phi) * mass f := by
  have hi := signal_mix hf phi_int phi_cont.measurable (2*r)
  have h := mass_mix (hf.sub hi) (μ := μ) (integrable_const (1:ℝ)) measurable_const H
  simp only [abs_one,integral_const,probReal_univ,one_smul,one_mul] at h
  exact h.trans ((mass_sub hf hi).trans (by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mass_mix hf phi_int phi_cont.measurable _)))

lemma high_hat (hf : Signal f) (H r t : ℝ) :
    hat (high μ H r f) t =
      charFun μ (-2*π*H*t) * (1 - cutoff (2*r*t)) * hat f t := by
  have hi := signal_mix hf phi_int phi_cont.measurable (2*r)
  rw [high,hat_tail (hf.sub hi),hat_sub hf hi,hat_smooth hf]
  ring

lemma cutoff_bound (t : ℝ) : ‖1-cutoff t‖ ≤ 1 := by
  rw [cutoff_value,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [bump.le_one (x := t)],by linarith [bump.nonneg (x := t)]⟩

def SmallTail (μ : Measure ℝ) (H r V : ℝ) : Prop :=
  ∀ t : ℝ, 1 < |2*r*t| → ‖charFun μ (-2*π*H*t)‖ ≤ 1/V^2

theorem high_energy (hf : Signal f) {H r V : ℝ} (h : SmallTail μ H r V) :
    (∫ x, high μ H r f x ^ 2) ≤ (1/V^2)^2 * ∫ x, f x^2 := by
  apply real_multiplier hf (signal_high hf _ _)
  intro t
  change ‖hat _ _‖ ≤ _ * ‖hat _ _‖
  rw [high_hat hf,Complex.norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_or_gt |2*r*t| 1 with ht | ht
  · rw [cutoff_one ht,sub_self,mul_zero,norm_zero]
    positivity
  rw [Complex.norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (cutoff_bound _)).trans (h t ht)

lemma eq_of_hat (hf : Signal f) (hg : Signal g) (he : ∀ t, hat f t = hat g t) :
    f =ᵐ[volume] g := by
  have hu := hf.sub hg
  have hh : (∫ x, (f-g) x ^ 2) ≤ (0:ℝ)^2 * ∫ x, f x ^ 2 := by
    apply real_multiplier hf hu
    intro t
    change ‖hat _ _‖ ≤ _
    rw [hat_sub hf hg,he,sub_self,norm_zero,zero_mul]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hu.square).mp
    (le_antisymm hh (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

theorem high_preserves (hf : Signal f) {r : ℝ}
    (h : ∀ t : ℝ, |r*t| ≤ 1 → hat f t = 0) (H : ℝ) :
    high μ H r f =ᵐ[volume] mix μ 1 H f := by
  apply eq_of_hat (signal_high hf _ _) (signal_mix hf (integrable_const _) measurable_const H)
  intro t
  change hat (high μ H r f) t = hat (mix μ 1 H f) t
  rw [high_hat hf,hat_tail hf]
  rcases le_or_gt |r*t| 1 with ht | ht
  · simp [h t ht]
  have he : 2 ≤ |2*r*t| := by
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  simp [cutoff_zero he]

lemma mix_add (hf : Signal f) (hg : Signal g) {w : ℝ → ℝ} {ν : Measure ℝ}
    (hw : Integrable w ν) (s : ℝ) :
    mix ν w s (f+g) = mix ν w s f + mix ν w s g := by
  ext x
  simp only [mix,Pi.add_apply,mul_add,integral_add (mix_int hf hw x s) (mix_int hg hw x s)]

lemma high_add (hf : Signal f) (hg : Signal g) (H r : ℝ) :
    high μ H r (f+g) = high μ H r f + high μ H r g := by
  unfold high
  rw [mix_add hf hg phi_int,add_sub_add_comm]
  exact mix_add (hf.sub (signal_mix hf phi_int phi_cont.measurable _))
    (hg.sub (signal_mix hg phi_int phi_cont.measurable _)) (integrable_const _) _

end
end Astra.Analysis
#print axioms Astra.Analysis.high_preserves
#print axioms Astra.Analysis.high_energy
