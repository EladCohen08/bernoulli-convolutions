import Renyi.GTimes

/-! # Choosing the prefix length with a linear lower bound -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Filter
noncomputable section

open Analysis Information

lemma choose_lengths {l δ : ℝ} (hl : 0 < l) (hu : l < 1) (hδ : 0 < δ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ j : ℕ in atTop, ∃ n L : ℕ, c*j ≤ n ∧
      (L:ℝ) ≤ (n:ℝ)^δ ∧ L ≤ n ∧ (j:ℝ)^d ≤ 2 * L ∧
      l^n * exp (-√(n:ℝ)) ≤ rad j ∧ scale (rad j) L ≤ l^n ∧ l^n ≤ 2 * scale (rad j) L := by
  let a := -log l/log 2
  let c := 1/(2*a)
  let t := min δ (1/2)
  let d := t/2
  have ha : 0 < a := div_pos (neg_pos.mpr (log_neg hl hu)) (log_pos (by norm_num))
  have hc : 0 < c := by unfold c; positivity
  have ht : 0 < t := lt_min hδ (by norm_num)
  have hd : 0 < d := half_pos ht
  have hd1 : d < t := half_lt_self ht
  have ht' : t ≤ 1/2 := min_le_right ..
  have hj := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [hj.eventually_ge_atTop (max 2 a),power_gap (show d < 1 by linarith) 4,
    power_gap hd1 (4/c^t), (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 1]
    with j h1 h2 h3 h4
  change max 2 a ≤ (j:ℝ)^d at h1
  obtain ⟨hx,ha'⟩ := max_le_iff.mp h1
  rw [rpow_one] at h2
  obtain ⟨n,L,hn,hL,hL',h5,h6⟩ := fit_levels ha hx ha' h2
  change c*j ≤ (n:ℝ) at hn
  have hn' : (1:ℝ) ≤ n := le_trans h4 hn
  have h7 : 4*(j:ℝ)^d ≤ (n:ℝ)^t := by
    apply le_trans _ (rpow_le_rpow (by positivity) hn ht.le)
    rw [mul_rpow hc.le (Nat.cast_nonneg _)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h3
    rwa [mul_comm (c^t)]
  have h8 : (L:ℝ) ≤ (n:ℝ)^t := by linarith
  have h9 : (L:ℝ) ≤ n := by
    simpa only [rpow_one] using h8.trans (rpow_le_rpow_of_exponent_le hn' (show t ≤ 1 by linarith))
  have hb := dyadic_bracket hl j n L h5 h6
  refine ⟨n,L,hn,h8.trans (rpow_le_rpow_of_exponent_le hn' (min_le_left ..)),
    by exact_mod_cast h9,hL,log_range ?_ hb.2,hb⟩
  rw [sqrt_eq_rpow]
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le hn' ht')
  have ht2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left ht2 (show 0 ≤ (L:ℝ)+1 by positivity)]

end
end Astra.Resolution
