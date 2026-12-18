import Renyi.YStrict
import Renyi.RPower

/-! # Logarithmic Fourier decay is invariant under a change of coordinates -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}

open Density
open Many (law)

lemma change_scale {b c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : 0 < b)
    (h : FourierDecay (μ.map (fun x => c+b*x))) : FourierDecay μ := by
  intro R
  obtain ⟨K,hK⟩ := h R
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let D := log B/log 2+1
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨K*D^R,fun t => ?_⟩
  let x := t/b
  have ht : b*x = t := mul_div_cancel₀ _ hb.ne'
  have hhp : 0 < log (2+|x|) := log_pos (by linarith [abs_nonneg x])
  have h1 := hK x
  rw [show (fun z : ℝ => c+b*z) = (fun z => c+z) ∘ (fun z => b*z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),charFun_map_const_add,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,charFun_map_mul,ht] at h1
  have hD : 0 ≤ D := add_nonneg (div_nonneg (log_nonneg hB) h2.le) zero_le_one
  have ht' : log (2+|t|) ≤ log (2+|x|)*D := by
    have ht1 : 2+|t| ≤ B*(2+|x|) := by
      rw [← ht,abs_mul,abs_of_pos hb]
      linarith [mul_le_mul_of_nonneg_right (show b ≤ B from le_max_right ..) (abs_nonneg x)]
    have ht2 := log_le_log (by positivity) ht1
    rw [log_mul hB'.ne' (by positivity)] at ht2
    unfold D
    rw [mul_add,mul_one]
    refine ht2.trans (add_le_add_left ?_ _)
    rw [← mul_div_assoc,le_div_iff₀ h2,mul_comm (log B)]
    exact mul_le_mul_of_nonneg_right (log_le_log (by norm_num)
      (by linarith [abs_nonneg x])) (log_nonneg hB)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_nonneg (by linarith [abs_nonneg t])) ht' R) (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

lemma pair_decay (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) : FourierDecay (law C.A (l^2)) := by
  obtain ⟨_,hF⟩ := base_exists hb ha hp hs
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  apply change_scale (c := C.c/(1-l^2)) C.pos
  rw [← grouped_law C (by decide) hu (by rw [pair_l hl];positivity)]
  intro R
  obtain ⟨K,hK⟩ := Many.biased_decay A hF R
  refine ⟨K,fun t => ?_⟩
  rw [Translate.abs_sign A hu,hl]
  exact hK t

end
end Astra.Oriented
