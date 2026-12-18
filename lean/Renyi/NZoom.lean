import Renyi.SqZoom

/-! # One-sided comparisons at discrete scales -/
open Real Filter Topology
namespace Astra.Stationary
open Square
noncomputable section

variable {r c : ℕ → ℝ} {x y b l C : ℝ} {f : ℝ → ℝ}

lemma scale_decay (hl : 0 < l) (hc : 0 < C) :
    Tendsto (fun n : ℕ => -log (C*l^n) / n) atTop (𝓝 (-log l)) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (-log C)).sub_const (log l)
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_mul hc.ne' (pow_pos hl _).ne',log_pow]
  field_simp
  ring

lemma zoom_lower (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (hf : Monotone f) (hp : ∀ t, 0 < t → 0 < f t) (hu : ∀ t, f t ≤ 1)
    (hc : ∀ n, f (r n) ≤ c n)
    (hx : Tendsto (fun n : ℕ => -log (c n) / n) atTop (𝓝 x))
    (hy : Tendsto (fun n : ℕ => -log (r n) / n) atTop (𝓝 y)) (hy' : 0 < y)
    (hb : b < x/y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b < log (f t) / log t := by
  have h1 := hx.div (zoom_succ hy) hy'.ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h1.eventually (eventually_gt_nhds hb)).and
    ((eventually_gt_atTop 0).and (ht.eventually (eventually_lt_nhds zero_lt_one))))
  filter_upwards [radii_cover hr ht N] with t h
  obtain ⟨n,hn,h1,h2⟩ := h
  obtain ⟨h3,h4,h5⟩ := hN n hn
  refine h3.trans_le ?_
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0),
    ← neg_div_neg_eq (log (f t)) (log t)]
  have ht0 := (hr _).trans h1
  have hft := hp t ht0
  exact div_le_div₀ (neg_nonneg.mpr (log_nonpos hft.le (hu t)))
    (neg_le_neg (log_le_log hft ((hf h2).trans (hc _))))
    (neg_pos.mpr (log_neg ht0 (h2.trans_lt h5))) (neg_le_neg (log_le_log (hr _) h1.le))

lemma zoom_upper (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (hf : Monotone f) (hu : ∀ t, f t ≤ 1)
    (hc : ∀ n, c n ≤ f (r n)) (hp : ∀ n, 0 < c n)
    (hx : Tendsto (fun n : ℕ => -log (c n) / n) atTop (𝓝 x))
    (hy : Tendsto (fun n : ℕ => -log (r n) / n) atTop (𝓝 y)) (hy' : 0 < y)
    (hb : x/y < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), log (f t) / log t < b := by
  have h2 := (zoom_succ hx).div hy hy'.ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h2.eventually (eventually_lt_nhds hb)).and
    ((eventually_gt_atTop 0).and (ht.eventually (eventually_lt_nhds zero_lt_one))))
  filter_upwards [radii_cover hr ht N] with t h
  obtain ⟨n,hn,h1,h2⟩ := h
  obtain ⟨h3,h4,h5⟩ := hN n hn
  refine lt_of_le_of_lt ?_ h3
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0),
    ← neg_div_neg_eq (log (f t)) (log t)]
  have ht0 := (hr _).trans h1
  have hh := (hc _).trans (hf h1.le)
  exact div_le_div₀ (neg_nonneg.mpr (log_nonpos (hp _).le (hh.trans (hu t))))
    (neg_le_neg (log_le_log (hp _) hh)) (neg_pos.mpr (log_neg (hr _) h5))
    (neg_le_neg (log_le_log ht0 h2))

end
end Astra.Stationary
