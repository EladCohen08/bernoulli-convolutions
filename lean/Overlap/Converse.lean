import Overlap.Rate

/-! # A lower bound on the entropy rate under absolute continuity
The differentiation argument of Astra.Density.Necessity applies to
the entire fiber of each prefix sum. Truncation then gives the result
without any integrability requirement on the logarithm of the density. -/
open MeasureTheory Filter Topology Real Metric Finset
open scoped ENNReal Classical
namespace Astra.Overlap
open Information Density
noncomputable section
variable {lam p : ℝ}

lemma fiber_distance (h0 : 0 ≤ lam) (h1 : lam < 1) (ω ω' : ℕ → Bool) (n : ℕ)
    (h : partSum lam n ω' = partSum lam n ω) : |bcSum lam ω' - bcSum lam ω| ≤ lam ^ n / (1 - lam) := by
  have hs := summable_term h0 h1 ω
  have hs' := summable_term h0 h1 ω'
  unfold bcSum
  rw [← hs'.tsum_sub hs]
  have hd : Summable (fun i => lam ^ i * dig (ω' i) - lam ^ i * dig (ω i)) := hs'.sub hs
  rw [← hd.sum_add_tsum_nat_add n]
  have hz : ∑ i ∈ Finset.range n, (lam ^ i * dig (ω' i) - lam ^ i * dig (ω i)) = 0 :=
    by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
  rw [hz, zero_add]
  have hg : HasSum (fun i => lam ^ n * lam ^ i) (lam ^ n / (1 - lam)) := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left (lam ^ n)
    simpa [div_eq_mul_inv] using this
  refine tsum_of_norm_bounded (f := fun i => lam ^ (i + n) * dig (ω' (i + n)) - lam ^ (i + n) * dig (ω (i + n))) hg (fun i => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h0 _), pow_add]
  have := abs_dig_sub_le (ω' (i + n)) (ω (i + n))
  have hp : 0 ≤ lam ^ n * lam ^ i := by positivity
  nlinarith

lemma first_value (lam : ℝ) (n : ℕ) (ω) :
    value n lam (firstBits n ω) = partSum lam n ω := by
  unfold partSum
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

lemma fiber_ball (h0 : 0 ≤ lam) (h1 : lam < 1) (hp : 0 < p) (hu : p < 1)
    (ω : ℕ → Bool) (n : ℕ) :
    ENNReal.ofReal (prob hp hu lam n (firstBits n ω)) ≤
      bernoulliConv lam p (closedBall (bcSum lam ω) (lam ^ n / (1 - lam))) := by
  let s := {v | partSum lam n v = partSum lam n ω}
  have hs : MeasurableSet s :=
    (show Measurable (partSum lam n) from
      Finset.measurable_sum _ (fun i _ => measurable_term lam i)) (measurableSet_singleton _)
  have hmass : (bitsMeasure p).real s = prob hp hu lam n (firstBits n ω) := by
    have h := prefix_expectation hp hu lam n (fun t => if t = partSum lam n ω then 1 else 0)
    have hi : (fun v => if partSum lam n v = partSum lam n ω then (1:ℝ) else 0) =
        s.indicator (fun _ => (1:ℝ)) := by ext v; simp [Set.indicator,s]
    rw [hi, integral_indicator hs, setIntegral_const, smul_eq_mul,mul_one] at h
    rw [h]
    simp [prefixLaw, Tensor.Law.mean, prob, mass, first_value]
  rw [← hmass,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    bernoulliConv, Measure.map_apply (measurable_bcSum h0 h1) measurableSet_closedBall]
  refine measure_mono fun v hv => ?_
  simp only [Set.mem_preimage, mem_closedBall, Real.dist_eq]
  exact fiber_distance h0 h1 ω v n hv

lemma ae_fiber_bound (h0 : 0 < lam) (h1 : lam < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hac : bernoulliConv lam p ≪ volume) :
    ∀ᵐ ω ∂bitsMeasure p, ∃ K : ℝ, ∀ᶠ n in atTop, log (prob hp0 hp1 lam n (firstBits n ω)) - n * log lam ≤ K := by
  set ν := bernoulliConv lam p with hνdef
  have hmeas := measurable_bcSum h0.le h1
  have hdiff := Besicovitch.ae_tendsto_rnDeriv ν volume
  have hfin := Measure.rnDeriv_lt_top ν volume
  have hν := hac.ae_le (hdiff.and hfin)
  have hP := ae_of_ae_map hmeas.aemeasurable hν
  filter_upwards [hP] with ω ⟨hlim, hlt⟩
  set x := bcSum lam ω
  set L := ν.rnDeriv volume x
  have hr : Tendsto (fun n : ℕ => lam ^ n / (1 - lam)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).div_const (1 - lam)
    · exact div_pos (pow_pos h0 n) (sub_pos.2 h1)
  have hev := (hlim.comp hr).eventually (gt_mem_nhds (ENNReal.lt_add_right hlt.ne one_ne_zero))
  have hLne : L + 1 ≠ ∞ := by simpa using hlt.ne
  set C := (L + 1).toReal
  have hC : ENNReal.ofReal C = L + 1 := ENNReal.ofReal_toReal hLne
  have hC1 : 1 ≤ C := by
    have := ENNReal.toReal_mono hLne (le_add_self : (1 : ℝ≥0∞) ≤ L + 1)
    simpa using this
  refine ⟨Real.log (C * (2 / (1 - lam))), ?_⟩
  filter_upwards [hev] with n hn
  simp only [Function.comp] at hn
  have hrpos : 0 < lam ^ n / (1 - lam) := div_pos (pow_pos h0 n) (sub_pos.2 h1)
  have hvol : volume (closedBall x (lam ^ n / (1 - lam))) =
      ENNReal.ofReal (2 * (lam ^ n / (1 - lam))) := Real.volume_closedBall x _
  have hvol0 : volume (closedBall x (lam ^ n / (1 - lam))) ≠ 0 := by
    rw [hvol]; simpa using hrpos
  have hvoltop : volume (closedBall x (lam ^ n / (1 - lam))) ≠ ∞ := by
    rw [hvol]; exact ENNReal.ofReal_ne_top
  have h1' : ν (closedBall x (lam ^ n / (1 - lam))) ≤
      ENNReal.ofReal (C * (2 * (lam ^ n / (1 - lam)))) := by
    rw [ENNReal.ofReal_mul (by linarith), hC, ← hvol]
    exact (ENNReal.div_le_iff hvol0 hvoltop).1 hn.le
  have h2 := fiber_ball h0.le h1 hp0 hp1 ω n
  have hprodpos := prob_pos hp0 hp1 lam n (firstBits n ω)
  have h3 : prob hp0 hp1 lam n (firstBits n ω) ≤ C * (2 * (lam ^ n / (1 - lam))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans h1')
  have hlog := Real.log_le_log hprodpos h3
  have he : C * (2 * (lam ^ n / (1 - lam))) = C * (2 / (1 - lam)) * lam ^ n := by
    field_simp
  have hA : 0 < C * (2 / (1 - lam)) := mul_pos (by linarith) (div_pos two_pos (sub_pos.2 h1))
  rw [he, Real.log_mul hA.ne' (pow_pos h0 n).ne', Real.log_pow] at hlog
  linarith

lemma word_integral (hp : 0 < p) (hu : p < 1) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∫ ω, f (firstBits n ω) ∂bitsMeasure p) = ∑ x, (coin n p hp hu).wt x * f x := by
  rw [← integral_map (measurable_firstBits n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [firstBits_wt hp hu,smul_eq_mul]

lemma prob_le_one (hp : 0 < p) (hu : p < 1) (lam : ℝ) (n : ℕ) (x) :
    prob hp hu lam n x ≤ 1 := by
  rw [← (coin n p hp hu).mass_one]
  refine sum_le_sum fun y _ => ?_
  split <;> simp [(positive hp hu n y).le]

theorem rate_ge_of_ac (h0 : 0 < lam) (h1 : lam < 1) (hp : 0 < p) (hu : p < 1)
    (hac : bernoulliConv lam p ≪ volume) : log lam⁻¹ ≤ rate hp hu lam := by
  let c := -log lam
  have hc : 0 ≤ c := neg_nonneg.mpr (log_nonpos h0.le h1.le)
  let g (n : ℕ) (x : Fin n → Bool) := min c (-log (prob hp hu lam n x) / (n:ℝ))
  let F (n : ℕ) (ω : ℕ → Bool) := g n (firstBits n ω)
  have hbound (n : ℕ) (ω) : ‖F n ω‖ ≤ c := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨(neg_nonpos.mpr hc).trans (le_min hc (div_nonneg ?_ (by positivity))),min_le_left ..⟩
    exact neg_nonneg.mpr (log_nonpos (prob_pos ..).le (prob_le_one ..))
  have ht : ∀ᵐ ω ∂bitsMeasure p, Tendsto (fun n => F n ω) atTop (𝓝 c) := by
    filter_upwards [ae_fiber_bound h0 h1 hp hu hac] with ω hω
    obtain ⟨K,hK⟩ := hω
    have hl : Tendsto (fun n : ℕ => min c (c - K / (n:ℝ))) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).min
        ((tendsto_const_nhds (x := c)).sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)) (a := K)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
      (Eventually.of_forall fun n => min_le_left ..)
    filter_upwards [hK,eventually_gt_atTop 0] with n hn hn0
    have hnp : 0 < (n:ℝ) := by positivity
    refine min_le_min le_rfl ?_
    rw [← mul_div_cancel_right₀ c hnp.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hnp.le
    unfold c
    linarith
  have hlim : Tendsto (fun n => ∫ ω, F n ω ∂bitsMeasure p) atTop (𝓝 c) := by
    have h := tendsto_integral_of_dominated_convergence (μ := bitsMeasure p)
      (F := F) (f := fun _ => c) (fun _ => c)
      (fun n => ((measurable_of_countable (g n)).comp (measurable_firstBits n)).aestronglyMeasurable)
      (integrable_const c) (fun n => Eventually.of_forall (hbound n)) ht
    simpa using h
  rw [log_inv]
  refine le_of_tendsto_of_tendsto hlim (entropy_limit hp hu lam) (Eventually.of_forall fun n => ?_)
  dsimp only [F]
  rw [word_integral hp hu n (g n), entropy,observed,Finset.sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) (positive hp hu n x).le

end
end Astra.Overlap
#print axioms Astra.Overlap.rate_ge_of_ac
