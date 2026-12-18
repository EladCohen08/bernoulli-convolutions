import Renyi.GLengths

/-! # Rapid band bounds without a lower bound on the contraction ratio -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Filter
noncomputable section

open Analysis Density Information Many MeasureTheory
variable {α : Type} [Fintype α] (A : Alphabet α)
variable [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma exceptional (k : ℕ) {j n L : ℕ} {c : ℝ} (hc : 0 < c) (hj : 0 < j)
    (hn : c*j ≤ (n:ℝ)) (hl : L ≤ n) {Q : ℝ} (hQ : 0 < Q) :
    Q * L * (n:ℝ)^(-((k+1:ℕ):ℝ)) ≤ Q/c^k * (1 / (j:ℝ)^k) := by
  have hj0 : (0:ℝ) < j := by positivity
  have hn0 : (0:ℝ) < n := (by positivity : 0 < c*j).trans_le hn
  rw [rpow_neg hn0.le,rpow_natCast,pow_succ,mul_assoc]
  have hh := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn k)
  rw [mul_pow] at hh
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (L:ℝ) ≤ n)
      (by positivity : 0 ≤ ((n:ℝ)^k*n)⁻¹)) hQ.le) ?_
  rw [show (n:ℝ) * ((n:ℝ)^k * n)⁻¹ = 1/(n:ℝ)^k by field_simp]
  exact (mul_le_mul_of_nonneg_left hh hQ.le).trans_eq (by field_simp)

theorem all_bands (lam : ℝ) (hl : 0 < lam) (hl' : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H)
    (hf : FourierDecay (law A lam)) (k : ℕ) :
    ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
      bandMass (law A lam) j ≤ K * (1 / (j:ℝ)^k) := by
  let B := 1 / (1 - lam)
  obtain ⟨δ,hδ,P,hP,Q,hQ,hclip⟩ := clipped_prefix A lam hl hl' hdist hsur
    (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
  obtain ⟨c,d,hc,hd,hfit⟩ := choose_lengths hl hl' hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclip
  have htail := tail_saving hf hd k
  refine ⟨(2 * envelopeCost B + 1) * π * P + (1 + mass phi) * (Q/c^k),?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop N,hfit,htail]
    with j hj hjN hfit' ht
  obtain ⟨n,L,hn,hL,hLn,hLd,hlow,hs,hS⟩ := hfit'
  have hN' : N ≤ n := by exact_mod_cast (le_trans hjN hn : (N:ℝ) ≤ n)
  have hclip' := hN n hN' _ (rad_pos _) L hL hlow hs
  have hr : rad j ≤ scale (rad j) L := by
    simpa [scale] using scale_mono (rad_pos j) (Nat.zero_le L)
  have hv := one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast hj) (n := k)
  have h := filtered_prefix (prefix_atomic A lam n) (prefix_mass A lam n)
    (scale_pos (rad_pos j) L) (rad_pos j) hr hP hclip' (support_bound A hl hl')
    (pow_pos hl n) hS hv (ht _ _ hLd hs)
  unfold bandMass
  rw [show rad (j+1) = rad j / 2 by unfold rad; rw [pow_succ]; ring]
  simp_rw [band_eq A hl hl' n (rad_pos j)]
  exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (exceptional k hc hj hn hLn hQ)
    (add_nonneg zero_le_one (mass_nonneg phi)))).trans_eq (by unfold B; ring))

end
end Astra.Resolution
