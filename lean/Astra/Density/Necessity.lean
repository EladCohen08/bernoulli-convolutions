import Astra.Density.Defs

/-!
# Necessity: absolute continuity forces `log (1/λ) < H(p)`

Argument (not the manuscript's; it needs no arithmetic of `λ`):
the cylinder of the first `n` bits of `ω` lies in a ball of radius `λ^n/(1-λ)` about `X ω`,
so `ν(B(X ω, r_n)) / (2 r_n) ≳ exp(Z_n ω)` where `Z_n = log P(cylinder) + n log(1/λ)`.
If `ν ≪ Leb`, Lebesgue differentiation bounds this ratio for a.e. `ω`.
If `H(p) ≤ log(1/λ)` and `p ≠ 1/2`, the CLT makes `Z_n > a` with probability bounded below for
every `a`, a contradiction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Metric
open scoped ENNReal

namespace Astra.Density

variable {lam p : ℝ}

lemma dig_nonneg (b : Bool) : 0 ≤ dig b := by cases b <;> simp [dig]
lemma dig_le_one (b : Bool) : dig b ≤ 1 := by cases b <;> simp [dig]
lemma abs_dig_sub_le (a b : Bool) : |dig a - dig b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [dig]

lemma summable_term (h0 : 0 ≤ lam) (h1 : lam < 1) (ω : ℕ → Bool) :
    Summable (fun i => lam ^ i * dig (ω i)) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg h0 i) (dig_nonneg _))
    (fun i => by simpa using mul_le_mul_of_nonneg_left (dig_le_one (ω i)) (pow_nonneg h0 i))
    (summable_geometric_of_lt_one h0 h1)

instance (lam p : ℝ) : IsProbabilityMeasure (bernoulliConv lam p) := by
  unfold bernoulliConv; infer_instance

/-- Two bit sequences agreeing below `n` have sums within `λ^n/(1-λ)`. -/
lemma bcSum_sub_le (h0 : 0 ≤ lam) (h1 : lam < 1) (ω ω' : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, ω' i = ω i) : |bcSum lam ω' - bcSum lam ω| ≤ lam ^ n / (1 - lam) := by
  have hs := summable_term h0 h1 ω
  have hs' := summable_term h0 h1 ω'
  unfold bcSum
  rw [← hs'.tsum_sub hs]
  have hd : Summable (fun i => lam ^ i * dig (ω' i) - lam ^ i * dig (ω i)) := hs'.sub hs
  rw [← hd.sum_add_tsum_nat_add n]
  have hz : ∑ i ∈ Finset.range n, (lam ^ i * dig (ω' i) - lam ^ i * dig (ω i)) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h i (Finset.mem_range.1 hi)]; ring)
  rw [hz, zero_add]
  have hg : HasSum (fun i => lam ^ n * lam ^ i) (lam ^ n / (1 - lam)) := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left (lam ^ n)
    simpa [div_eq_mul_inv] using this
  refine tsum_of_norm_bounded (f := fun i => lam ^ (i + n) * dig (ω' (i + n)) - lam ^ (i + n) * dig (ω (i + n))) hg (fun i => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h0 _), pow_add]
  have := abs_dig_sub_le (ω' (i + n)) (ω (i + n))
  have hp : 0 ≤ lam ^ n * lam ^ i := by positivity
  nlinarith

lemma continuous_bcSum (h0 : 0 ≤ lam) (h1 : lam < 1) : Continuous (bcSum lam) := by
  unfold bcSum
  refine continuous_tsum (u := fun i => lam ^ i) (fun i => ?_) (summable_geometric_of_lt_one h0 h1)
    (fun i ω => ?_)
  · exact continuous_const.mul ((continuous_of_discreteTopology (f := dig)).comp (continuous_apply i))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), abs_of_nonneg (dig_nonneg _)]
    exact mul_le_of_le_one_right (pow_nonneg h0 _) (dig_le_one _)

lemma measurable_bcSum (h0 : 0 ≤ lam) (h1 : lam < 1) : Measurable (bcSum lam) :=
  (continuous_bcSum h0 h1).measurable


/-- Probability weight of one bit. -/
def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Log-probability of one bit. -/
noncomputable def logwt (p : ℝ) (b : Bool) : ℝ := if b then Real.log p else Real.log (1 - p)

lemma wt_pos (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) : 0 < wt p b := by
  cases b <;> simp [wt] <;> linarith

lemma log_wt (b : Bool) : Real.log (wt p b) = logwt p b := by
  cases b <;> simp [wt, logwt]

lemma toNNReal_projIcc {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    unitInterval.toNNReal (Set.projIcc (0 : ℝ) 1 zero_le_one q) = q.toNNReal := by
  apply NNReal.eq
  rw [unitInterval.coe_toNNReal, Set.projIcc_of_mem _ ⟨h0, h1⟩, Real.coe_toNNReal _ h0]

lemma bitMeasure_singleton (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bitMeasure p {b} = ENNReal.ofReal (wt p b) := by
  cases b
  · rw [bitMeasure, bernoulliMeasure_apply _ (measurableSet_singleton _)]
    simp [wt, ENNReal.ofReal]
    exact toNNReal_projIcc (by linarith) (by linarith)
  · rw [bitMeasure, bernoulliMeasure_apply _ (measurableSet_singleton _)]
    simp [wt, ENNReal.ofReal]
    exact toNNReal_projIcc hp0 hp1

/-- The cylinder of the first `n` bits of `ω`. -/
def cyl (ω : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  Set.pi (Finset.range n : Set ℕ) (fun i => {ω i})

lemma bitsMeasure_cyl (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ℕ → Bool) (n : ℕ) :
    bitsMeasure p (cyl ω n) = ENNReal.ofReal (∏ i ∈ Finset.range n, wt p (ω i)) := by
  rw [cyl, bitsMeasure, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by cases (ω i) <;> simp [wt] <;> linarith)]
  exact Finset.prod_congr rfl (fun i _ => bitMeasure_singleton hp0 hp1 _)

lemma cyl_subset (h0 : 0 ≤ lam) (h1 : lam < 1) (ω : ℕ → Bool) (n : ℕ) :
    cyl ω n ⊆ bcSum lam ⁻¹' closedBall (bcSum lam ω) (lam ^ n / (1 - lam)) := by
  intro ω' h'
  simp only [Set.mem_preimage, mem_closedBall, Real.dist_eq]
  refine bcSum_sub_le h0 h1 ω ω' n (fun i hi => ?_)
  have := h' i (by simpa using hi)
  simpa using this

/-- The cylinder mass is a lower bound for the mass of the ball. -/
lemma cyl_le_ball (h0 : 0 ≤ lam) (h1 : lam < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : ℕ → Bool) (n : ℕ) :
    ENNReal.ofReal (∏ i ∈ Finset.range n, wt p (ω i)) ≤
      bernoulliConv lam p (closedBall (bcSum lam ω) (lam ^ n / (1 - lam))) := by
  rw [bernoulliConv, Measure.map_apply (measurable_bcSum h0 h1) measurableSet_closedBall,
    ← bitsMeasure_cyl hp0 hp1]
  exact measure_mono (cyl_subset h0 h1 ω n)


/-- `Z_n ω = log P(cyl ω n) + n log(1/λ)`. -/
noncomputable def Zn (lam p : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ i ∈ Finset.range n, logwt p (ω i) - n * Real.log lam

lemma measurable_Zn (n : ℕ) : Measurable (Zn lam p n) := by
  have : Zn lam p n = fun ω => ∑ i ∈ Finset.range n, logwt p (ω i) - n * Real.log lam := rfl
  rw [this]
  refine (Finset.measurable_sum _ (fun i _ => ?_)).sub_const _
  exact (measurable_of_countable (logwt p)).comp (measurable_pi_apply i)

/-- **Lebesgue differentiation step.** If `ν ≪ Leb`, then for a.e. bit sequence the normalized
cylinder masses `exp (Z_n)` stay bounded. -/
lemma ae_Zn_bounded (h0 : 0 < lam) (h1 : lam < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hac : bernoulliConv lam p ≪ volume) :
    ∀ᵐ ω ∂bitsMeasure p, ∃ K : ℝ, ∀ᶠ n in atTop, Zn lam p n ω ≤ K := by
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
  have h2 := cyl_le_ball h0.le h1 hp0.le hp1.le ω n
  have hprodpos : 0 < ∏ i ∈ Finset.range n, wt p (ω i) :=
    Finset.prod_pos (fun i _ => wt_pos hp0 hp1 _)
  have h3 : ∏ i ∈ Finset.range n, wt p (ω i) ≤ C * (2 * (lam ^ n / (1 - lam))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans h1')
  have hlog := Real.log_le_log hprodpos h3
  rw [Real.log_prod (fun i _ => (wt_pos hp0 hp1 _).ne')] at hlog
  simp_rw [log_wt] at hlog
  have he : C * (2 * (lam ^ n / (1 - lam))) = C * (2 / (1 - lam)) * lam ^ n := by
    field_simp
  have hA : 0 < C * (2 / (1 - lam)) := mul_pos (by linarith) (div_pos two_pos (sub_pos.2 h1))
  rw [he, Real.log_mul hA.ne' (pow_pos h0 n).ne', Real.log_pow] at hlog
  unfold Zn
  linarith


lemma integral_bit (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂bitMeasure p = p * f true + (1 - p) * f false := by
  rw [bitMeasure, integral_bernoulliMeasure, Set.projIcc_of_mem _ ⟨hp0, hp1⟩]
  simp [smul_eq_mul]

lemma map_bits_eval (i : ℕ) : (bitsMeasure p).map (fun ω => ω i) = bitMeasure p :=
  Measure.infinitePi_map_eval (fun _ : ℕ => bitMeasure p) i

lemma integral_bits_eval (f : Bool → ℝ) (i : ℕ) :
    ∫ ω, f (ω i) ∂bitsMeasure p = ∫ b, f b ∂bitMeasure p := by
  rw [← map_bits_eval (p := p) i, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

/-- **Anti-concentration from the CLT.** If `p ≠ 1/2` and `H(p) ≤ log(1/λ)`, then for every level
`a` the event `Z_n > a` has probability bounded below, for arbitrarily large `n`. -/
lemma clt_lower (hp0 : 0 < p) (hp1 : p < 1) (hp2 : p ≠ 1 / 2)
    (hH : Real.binEntropy p ≤ Real.log (1 / lam)) :
    ∃ g : ℝ≥0∞, g ≠ 0 ∧ ∀ a : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      g ≤ bitsMeasure p {ω | a < Zn lam p n ω} := by
  set P := bitsMeasure p with hPdef
  set X : ℕ → (ℕ → Bool) → ℝ := fun i ω => logwt p (ω i) with hXdef
  have hmX : Measurable (logwt p) := measurable_of_countable _
  have hmXi : ∀ i, Measurable (X i) := fun i => hmX.comp (measurable_pi_apply i)
  have hindep : iIndepFun X P := iIndepFun_infinitePi (fun _ => hmX)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    { aemeasurable_fst := (hmXi i).aemeasurable
      aemeasurable_snd := (hmXi 0).aemeasurable
      map_eq := by
        change P.map (logwt p ∘ fun ω => ω i) = P.map (logwt p ∘ fun ω => ω 0)
        rw [← Measure.map_map hmX (measurable_pi_apply i),
          ← Measure.map_map hmX (measurable_pi_apply 0), map_bits_eval, map_bits_eval] }
  have hmem : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hmXi 0).aestronglyMeasurable (|Real.log p| + |Real.log (1 - p)|)
      (Eventually.of_forall fun ω => ?_)
    simp only [hXdef, Real.norm_eq_abs]
    cases ω 0 <;> simp [logwt]
  set m := P[X 0] with hmdef
  have hmean : m = -Real.binEntropy p := by
    rw [hmdef, hXdef]
    simp only
    rw [integral_bits_eval (fun b => logwt p b) 0, integral_bit hp0.le hp1.le]
    simp [logwt, Real.binEntropy, Real.log_inv]
    ring
  have hvar : Var[X 0; P] ≠ 0 := by
    rw [variance_eq_integral (hmXi 0).aemeasurable, ← hmdef, hXdef]
    simp only
    rw [integral_bits_eval (fun b => (logwt p b - m) ^ 2) 0, integral_bit hp0.le hp1.le]
    simp only [logwt, ite_true, Bool.false_eq_true, ite_false]
    intro h0
    have ha : 0 ≤ p * (Real.log p - m) ^ 2 := by positivity
    have hb : 0 ≤ (1 - p) * (Real.log (1 - p) - m) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have ha0 : p * (Real.log p - m) ^ 2 = 0 := by linarith
    have hb0 : (1 - p) * (Real.log (1 - p) - m) ^ 2 = 0 := by linarith
    have h1 : Real.log p = m := by
      rcases mul_eq_zero.1 ha0 with h | h
      · linarith
      · linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h]
    have h2 : Real.log (1 - p) = m := by
      rcases mul_eq_zero.1 hb0 with h | h
      · linarith
      · linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h]
    have : p = 1 - p := Real.log_injOn_pos (Set.mem_Ioi.2 hp0) (Set.mem_Ioi.2 (by linarith))
      (h1.trans h2.symm)
    exact hp2 (by linarith)
  set v := (Var[X 0; P]).toNNReal with hvdef
  have hv : v ≠ 0 := by
    rw [hvdef]
    intro h
    rw [Real.toNNReal_eq_zero] at h
    exact hvar (le_antisymm h (variance_nonneg _ _))
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 v) (Y := id)
    HasLaw.id hmem hindep hident
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  set g := gaussianReal 0 v (Set.Ioi 1) with hgdef
  have hg : g ≠ 0 := fun h => by
    have := gaussianReal_absolutelyContinuous' 0 hv h
    simp at this
  refine ⟨g / 2, by simp [hg], fun a N => ?_⟩
  have hlt : g / 2 < g := ENNReal.half_lt_self hg (measure_ne_top _ _)
  have hev := eventually_lt_of_lt_liminf (hlt.trans_le hport)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop (max N (⌈a ^ 2⌉₊ + 1)))).exists
  refine ⟨n, le_of_max_le_left hn2, hn1.le.trans ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Ioi]
  apply measure_mono
  intro ω hω
  simp only [Set.mem_preimage, Set.mem_Ioi] at hω
  simp only [Set.mem_ofPred_eq]
  have hn1' : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (by omega) (le_of_max_le_right hn2)
    exact_mod_cast this
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hD : Real.sqrt n < ∑ k ∈ Finset.range n, X k ω - n * m := by
    have := (lt_inv_mul_iff₀ hsq).1 hω
    linarith
  have ha : a < Real.sqrt n := by
    have hna : a ^ 2 < n := by
      have h1 : a ^ 2 ≤ (⌈a ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈a ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn2
      push_cast at h2
      linarith
    calc a ≤ |a| := le_abs_self a
      _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ < Real.sqrt n := Real.sqrt_lt_sqrt (sq_nonneg _) hna
  have hZ : Zn lam p n ω = (∑ k ∈ Finset.range n, X k ω - n * m) +
      n * (Real.log (1 / lam) - Real.binEntropy p) := by
    rw [Zn, hmean, one_div, Real.log_inv]
    ring
  rw [hZ]
  have : 0 ≤ (n : ℝ) * (Real.log (1 / lam) - Real.binEntropy p) :=
    mul_nonneg (by positivity) (by linarith)
  linarith


/-- Singularity at and below the entropy threshold (for `p ≠ 1/2`; any `0 < λ < 1`). -/
theorem not_ac_of_entropy_le (h0 : 0 < lam) (h1 : lam < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hp2 : p ≠ 1 / 2) (hH : Real.binEntropy p ≤ Real.log (1 / lam)) :
    ¬ bernoulliConv lam p ≪ volume := by
  intro hac
  set P := bitsMeasure p
  have hae := ae_Zn_bounded h0 h1 hp0 hp1 hac
  set E : ℕ → Set (ℕ → Bool) := fun k => {ω | ∀ n ≥ k, Zn lam p n ω ≤ k} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => by
    have : E k = ⋂ n, ⋂ (_ : n ≥ k), {ω | Zn lam p n ω ≤ k} := by ext; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_Zn n) measurable_const
  have hmono : Monotone E := fun k k' hk ω hω n hn => by
    have := hω n (le_trans hk hn)
    have : (k : ℝ) ≤ k' := by exact_mod_cast hk
    linarith
  have hcompl_anti : Antitone fun k => (E k)ᶜ := fun k k' hk => Set.compl_subset_compl.2 (hmono hk)
  have hae' : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k := by
    filter_upwards [hae] with ω ⟨K, hK⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hK
    refine Set.mem_iUnion.2 ⟨max N ⌈K⌉₊, fun n hn => ?_⟩
    have h1 := hN n (le_of_max_le_left hn)
    have h2 : K ≤ ((max N ⌈K⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil K).trans (by exact_mod_cast le_max_right N ⌈K⌉₊)
    linarith
  have hnull : P (⋂ k, (E k)ᶜ) = 0 := by
    rw [← Set.compl_iUnion]
    exact ae_iff.1 hae'
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun k => (hEm k).compl.nullMeasurableSet)
    hcompl_anti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at htend
  obtain ⟨g, hg, hclt⟩ := clt_lower (lam := lam) hp0 hp1 hp2 hH
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htend).2 g (pos_iff_ne_zero.2 hg)).exists
  obtain ⟨n, hn, hgn⟩ := hclt k k
  have hsub : {ω | (k : ℝ) < Zn lam p n ω} ⊆ (E k)ᶜ := fun ω hω hEω => by
    have := hEω n hn
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  have := hgn.trans (measure_mono hsub)
  exact absurd hk (not_lt.2 this)

/-- **Necessity (the "only if" direction of the target), for every real `1/2 < λ < 1`.**
Absolute continuity forces the strict inequality `log (1/λ) < H(p)`. -/
theorem entropy_gt_of_ac (h0 : 1 / 2 < lam) (h1 : lam < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hac : bernoulliConv lam p ≪ volume) : Real.log (1 / lam) < Real.binEntropy p := by
  by_contra hH
  push Not at hH
  have hp2 : p ≠ 1 / 2 := by
    rintro rfl
    have hlt : Real.log (1 / lam) < Real.log 2 := by
      apply Real.log_lt_log (by positivity)
      rw [div_lt_iff₀ (by linarith)]
      linarith
    rw [one_div 2, Real.binEntropy_two_inv] at hH
    linarith
  exact not_ac_of_entropy_le (by linarith) h1 hp0 hp1 hp2 hH hac

end Astra.Density

