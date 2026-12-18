import Renyi.SqCosine

/-! # Uniform analytic estimates for the positive, thinned Fourier factors -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} [Fintype Ω] {β δ u v g : ℝ}

lemma smooth_trig (P : Law Ω) (X : Ω → ℝ) (hx : ∀ i, |X i| ≤ 1)
    (x y : ℝ) : P.trig X x - P.trig X y ≤ |x-y| := by
  rw [Law.trig,Law.trig,← P.sub]
  apply P.le
  intro i
  refine (le_abs_self _).trans ((abs_cos_sub_cos_le _ _).trans ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

lemma smooth_cost (P : Law Ω) (X : Ω → ℝ) (hx : ∀ i, |X i| ≤ 1)
    (hδ : 0 < δ) (hl : ∀ t, δ ≤ P.trig X t) (x y : ℝ) :
    |-log (P.trig X x) - -log (P.trig X y)| ≤ δ⁻¹ * |x-y| := by
  have hp (t) := hδ.trans_le (hl t)
  rw [neg_sub_neg,inv_mul_eq_div,abs_le]
  constructor
  · have h := log_error (hp x) (hl y) hδ (abs_nonneg _) (smooth_trig P X hx x y)
    linarith
  rw [abs_sub_comm x y]
  exact log_error (hp y) (hl x) hδ (abs_nonneg _) (smooth_trig P X hx y x)

lemma tidy_of_gentle {k : ℝ → ℝ} {C K : ℝ} (hK : 0 ≤ K)
    (hk : Gentle β k K) (hz : k 0 = 0) (hn : ∀ x, 0 ≤ k x) (hh : ∀ x, k x ≤ C) :
    Tidy β k (max 1 (max C K)) := by
  refine ⟨le_max_left ..,hn,fun x => (hh x).trans ((le_max_left ..).trans (le_max_right ..)),
    fun n t ht => ?_⟩
  have he := hk n t 0
  rw [show charge β k n 0 = 0 by simp [charge,hz],sub_zero,sub_zero] at he
  exact ((le_abs_self _).trans (he.trans (mul_le_of_le_one_right hK ht))).trans
    ((le_max_right ..).trans (le_max_right ..))

lemma slack (hu : 0 < u) (huv : u < v) (hv : v < 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    -log (1-u+u*g) ≤ (1-(v-u)*(1-v)) * -log (1-v+v*g) := by
  let x := 1-u+u*g
  let y := 1-v+v*g
  have hx : 0 < x := by unfold x; nlinarith
  have hy : 1-v ≤ y := le_add_of_nonneg_right (mul_nonneg (hu.trans huv).le hg)
  have hy' : 0 < y := (sub_pos.mpr hv).trans_le hy
  have hxy : (v-u)*(1-g) ≤ 1-y/x := by
    rw [one_sub_div hx.ne',le_div_iff₀ hx]
    have h1 : x ≤ 1 := by unfold x; nlinarith
    refine (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr huv.le)
      (sub_nonneg.mpr hg')) h1).trans_eq ?_
    unfold x y; ring
  have h1 := minus_log_ge (div_pos hy' hx)
  rw [log_div hy'.ne' hx.ne'] at h1
  have h2 : log 1-log y ≤ (1-g)/(1-v) := log_error one_pos hy (sub_pos.mpr hv)
    (sub_nonneg.mpr hg') (by unfold y; nlinarith)
  rw [log_one,div_eq_inv_mul] at h2
  have h3 : (-log y)*(1-v) ≤ 1-g := by
    rw [← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hv)] at h2
    linarith
  change -log x ≤ _ * -log y
  linarith only [hxy,h1,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr huv.le)]

lemma slack_range (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    0 < 1-(v-u)*(1-v) ∧ 1-(v-u)*(1-v) < 1 := by
  constructor
  · nlinarith
  · linarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hv)]

end
end Astra.Square
