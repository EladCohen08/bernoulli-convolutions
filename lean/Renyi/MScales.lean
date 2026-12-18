import Renyi.MHeavy

/-! # One-sided bounds at geometric scales and all intermediate radii -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x : X} {l a b C : ℝ}

omit [SecondCountableTopology X] in
lemma lower_at_scales (hl : 0 < l) (hu : l < 1)
    (hx : x ∈ μ.support) (hb : b < a / (-log l))
    (hh : ∀ᶠ n : ℕ in atTop, μ.real (closedBall x (l^n)) < exp (-(a*n))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), b < Low.exponent μ r x := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu
  have hy : Tendsto (fun n : ℕ => -log (l^n) / n) atTop (𝓝 (-log l)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_pow]
    field_simp
  have hy' := (tendsto_const_nhds (x := a)).div (Square.zoom_succ hy) (neg_pos.mpr (log_neg hl hu)).ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hh.and ((hy'.eventually (eventually_gt_nhds hb)).and (eventually_gt_atTop 0)))
  filter_upwards [Square.radii_cover (pow_pos hl) ht N,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr'
  obtain ⟨n,hn,h1,h2⟩ := hr
  obtain ⟨h3,h4,h5⟩ := hN n hn
  have hp := (pow_pos hl (n+1)).trans h1
  have hf : 0 < μ.real (closedBall x r) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds _ hp)).ne' (measure_ne_top _ _)
  have he := log_le_log hf ((measureReal_mono (closedBall_subset_closedBall h2)).trans h3.le)
  rw [log_exp] at he
  refine h4.trans_le ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div,Low.exponent,← neg_div_neg_eq (log _) (log r)]
  exact div_le_div₀ (neg_nonneg.mpr (log_nonpos hf.le measureReal_le_one)) (by linarith)
    (neg_pos.mpr (log_neg hp hr')) (neg_le_neg (log_le_log (pow_pos hl _) h1.le))

omit [SecondCountableTopology X] in
lemma upper_at_scales (hl : 0 < l) (hu : l < 1) (hc : 0 < C)
    (hb : a / (-log l) < b)
    (hh : ∀ᶠ n : ℕ in atTop, exp (-(a*n)) ≤ μ.real (closedBall x (C*l^n))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Low.exponent μ r x < b := by
  have ht : Tendsto (fun n : ℕ => C*l^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu).const_mul C
  have hy : Tendsto (fun n : ℕ => -log (C*l^n) / n) atTop (𝓝 (-log l)) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (-log C)).sub_const (log l)
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_mul hc.ne' (pow_pos hl _).ne',log_pow]
    field_simp
    ring
  have hx : Tendsto (fun n : ℕ => a*n/n) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_right₀ _ (by positivity)]
  have he := (Square.zoom_succ hx).div hy (neg_pos.mpr (log_neg hl hu)).ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_add_atTop_nat 1).eventually hh).and ((he.eventually (eventually_lt_nhds hb)).and
      ((eventually_gt_atTop 0).and (ht.eventually (eventually_lt_nhds zero_lt_one)))))
  filter_upwards [Square.radii_cover (fun n => mul_pos hc (pow_pos hl n)) ht N] with r hr
  obtain ⟨n,hn,h1,h2⟩ := hr
  obtain ⟨h3,h4,h5,h6⟩ := hN n hn
  have hp := (mul_pos hc (pow_pos hl (n+1))).trans h1
  have hf := h3.trans (measureReal_mono (closedBall_subset_closedBall h1.le) (measure_ne_top _ _))
  have he' := log_le_log (exp_pos _) hf
  rw [log_exp] at he'
  refine lt_of_le_of_lt ?_ h4
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (show (n:ℝ) ≠ 0 by positivity),Low.exponent,
    ← neg_div_neg_eq (log _) (log r)]
  have hN' := log_nonpos ((exp_pos _).le.trans hf) measureReal_le_one
  exact div_le_div₀ (by linarith)
    (by linarith) (neg_pos.mpr (log_neg (mul_pos hc (pow_pos hl n)) h6))
    (neg_le_neg (log_le_log hp h2))

end
end Astra.Stationary
