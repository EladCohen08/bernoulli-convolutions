import Astra.ScaleChoice

/-! # From Fourier decay to the small multiplier on the chosen band -/
open Real Filter MeasureTheory
namespace Astra.Analysis
open Astra.Information Astra.Density
noncomputable section

lemma log_tail {r H t : ℝ} {L : ℕ} (hr : 0 < r) (hH : scale r L ≤ H)
    (ht : 1 < |2*r*t|) :
    L * log 2 ≤ log (2 + |-2*π*H*t|) := by
  have hh := (scale_pos hr L).trans_le hH
  have he : (2:ℝ)^L ≤ |-2*π*H*t| := by
    simp only [abs_mul,abs_neg,abs_of_pos hr,abs_of_pos pi_pos,abs_of_pos hh,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at ht ⊢
    have h1 := mul_le_mul_of_nonneg_left ht.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) L)
    have h2 := mul_le_mul_of_nonneg_right hH (abs_nonneg t)
    unfold scale at h2
    linarith only [h1,h2,mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_three])
      (mul_nonneg hh.le (abs_nonneg t))]
  rw [← log_pow]
  exact log_le_log (by positivity) (by linarith)

theorem tail_saving {μ : Measure ℝ} (hf : FourierDecay μ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (L : ℕ) (H : ℝ), (j:ℝ)^d ≤ 2 * L → scale (rad j) L ≤ H →
      SmallTail μ H (rad j) ((j:ℝ)^k) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (((k*2+1:ℕ):ℝ)/d)
  have hdA : ((k*2+1:ℕ):ℝ) ≤ d*(A:ℝ) := by linarith [(div_lt_iff₀ hd).mp hA]
  obtain ⟨C,hC⟩ := hf A
  let c := log 2 / 2
  have hc : 0 < c := half_pos (log_pos (by norm_num))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hc A)).eventually_ge_atTop C]
    with j hj hj'
  intro L H hL hH t ht
  let T := -2*π*H*t
  have hj0 : (0:ℝ) < j := by positivity
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hlog : c * (j:ℝ)^d ≤ log (2 + |T|) := by
    refine le_trans ?_ (log_tail (rad_pos _) hH ht)
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hL (log_pos (by norm_num : (1:ℝ)<2)).le]
  have hp : c^A * (j:ℝ)^(k*2+1) ≤ log (2 + |T|)^A := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog A)
    rw [mul_pow,← rpow_mul_natCast hj0.le]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_natCast] using rpow_le_rpow_of_exponent_le hj1 hdA) (by positivity)
  have hm := (mul_le_mul_of_nonneg_left hp (norm_nonneg (charFun μ T))).trans
    ((hC T).trans hj')
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < c^A * (j:ℝ) by positivity)
  rw [pow_succ, pow_mul] at hm
  exact le_trans (le_of_eq (by ring)) (hm.trans_eq (one_mul _).symm)

end
end Astra.Analysis
#print axioms Astra.Analysis.tail_saving
