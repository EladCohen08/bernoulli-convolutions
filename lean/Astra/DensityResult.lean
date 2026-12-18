import Astra.SmallTail

/-! # Absolute continuity of separated binary Bernoulli convolutions

The clipped prefix estimate, the Fourier estimate on the unused digits
and the scale selection together give summable L¹ differences of
successive smoothings. The weak limit is therefore absolutely continuous.
-/
open Real MeasureTheory Filter
namespace Astra.Analysis
open Astra.Information Astra.Density
noncomputable section

def bandMass (μ : Measure ℝ) (j : ℕ) :=
  ∫ x, |smooth μ phi (rad (j+1)) x - smooth μ phi (rad j) x|

private lemma exceptional (k : ℕ) {j n L : ℕ} (hj : 0 < j) (hn : j ≤ n) (hl : L ≤ n)
    {Q : ℝ} (hQ : 0 < Q) :
    Q * L * (n:ℝ)^(-((k+1:ℕ):ℝ)) ≤ Q * (1 / (j:ℝ)^k) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hj.trans_le hn
  have hj0 : (0:ℝ) < j := by positivity
  rw [rpow_neg hn0.le, rpow_natCast, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ.le
  refine le_trans (mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ n by exact_mod_cast hl)
    (by positivity)) ?_
  rw [show (n:ℝ) * ((n:ℝ)^k * n)⁻¹ = 1/(n:ℝ)^k by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hj0.le (by exact_mod_cast hn) _)

lemma half_of_surplus {lam p : ℝ} (hl : 0 < lam)
    (hsur : log (1 / lam) < binEntropy p) : 1/2 < lam := by
  have h := (log_lt_log_iff (by positivity) (by norm_num)).mp
    (hsur.trans_le binEntropy_le_log_two)
  linarith [(div_lt_iff₀ hl).mp h]

/-- Every fixed inverse power is available for the dyadic differences
of the chosen cutoff. The scale window may depend on the power. -/
theorem separated_band (lam : ℝ) (hl : 0 < lam) (hl' : lam < 1)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hdist : ExpSeparated lam)
    (hsur : log (1 / lam) < binEntropy p)
    (hf : FourierDecay (bernoulliConv lam p)) (k : ℕ) :
    ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
      bandMass (bernoulliConv lam p) j ≤ K * (1 / (j:ℝ)^k) := by
  let B := 1 / (1 - lam)
  obtain ⟨δ,hδ,P,hP,Q,hQ,hclip⟩ := clipped_prefix lam hl hl' hdist hp hp' hsur
    (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
  obtain ⟨d,hd,hfit⟩ := choose_scales (half_of_surplus hl hsur) hl' hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclip
  have htail := tail_saving hf hd k
  refine ⟨(2 * envelopeCost B + 1) * π * P + (1 + mass phi) * Q,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,hfit,htail]
    with j hj hjN hfit' ht
  obtain ⟨n,L,hn,hL,hLn,hLd,hlow,hs,hS⟩ := hfit'
  have hc := hN n (hjN.trans hn) _ (rad_pos _) L hL hlow hs
  have hr : rad j ≤ scale (rad j) L := by
    simpa [scale] using scale_mono (rad_pos j) (Nat.zero_le L)
  have hv := one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast hj) (n := k)
  have h := filtered_prefix (prefix_atomic hp hp' lam n) (prefix_mass lam hp hp' n)
    (scale_pos (rad_pos j) L) (rad_pos j) hr hP hc (support_bound hl hl' p)
    (pow_pos hl n) hS hv (ht _ _ hLd hs)
  unfold bandMass
  rw [show rad (j+1) = rad j / 2 by unfold rad; rw [pow_succ]; ring]
  simp_rw [band_eq hl hl' hp hp' n (rad_pos j)]
  exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (exceptional k hj hn hLn hQ)
    (add_nonneg zero_le_one (mass_nonneg phi)))).trans_eq (by unfold B; ring))

/-- Absorb the finitely many exceptional indices into a single constant. -/
private lemma extend_bound (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ᶠ j : ℕ in atTop, f j ≤ K * (1 / (j:ℝ)^2)) :
    ∃ C : ℝ, ∀ j : ℕ, f j ≤ C * (1 / ((j+1:ℕ):ℝ)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := ((Finset.range (N+1)).finite_toSet.image
    (fun j : ℕ => f j * ((j+1:ℕ):ℝ)^2)).bddAbove
  refine ⟨max B (4 * |K|),fun j => ?_⟩
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  by_cases hj : j ≤ N
  · exact (hB ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩).trans (le_max_left _ _)
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hK := (hN j (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hK
  have hg : ((j+1:ℕ):ℝ)^2 ≤ 4 * (j:ℝ)^2 := by push_cast; nlinarith
  apply le_trans _ (le_max_right _ _)
  rcases le_total 0 (f j) with hp | hn
  · linarith only [hK,mul_le_mul_of_nonneg_left hg hp]
  exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)

theorem band_estimate : BandEstimate := by
  intro lam p hl hl' hp hp' he hs hf
  obtain ⟨K,h⟩ := separated_band lam hl hl' hp hp' he hs hf 2
  exact ⟨phi,phi_cont,phi_int,phi_mass,extend_bound _ K h⟩

theorem analytic_binary : MainAnalyticBinary :=
  fun lam p hl hl' hp hp' he hs hf =>
    ac_of_band_decay (band_estimate lam p hl hl' hp hp' he hs hf)

theorem rational_band (lam : ℚ) (h0 : (1/2:ℚ) < lam) (h1 : lam < 1)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / (lam:ℝ)) < binEntropy p) (k : ℕ) :
    ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
      bandMass (bernoulliConv lam p) j ≤ K * (1 / (j:ℝ)^k) :=
  separated_band lam (lt_trans (by norm_num) (rat_half_lt h0)) (rat_lt_one h1)
    hp hp' (expSeparated_rat lam (lt_trans (by norm_num) h0) h1) hsur
    (fourierDecay_rat lam h0 h1 p hp hp') k

end
end Astra.Analysis

namespace Astra.Density

/-- The full rational binary criterion, with no additional hypotheses. -/
theorem rational_binary : Target :=
  target_of_mainAnalytic Analysis.analytic_binary

end Astra.Density
#print axioms Astra.Analysis.rational_band
#print axioms Astra.Analysis.band_estimate
#print axioms Astra.Analysis.analytic_binary
#print axioms Astra.Density.rational_binary
