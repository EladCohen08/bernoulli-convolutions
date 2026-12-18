import Renyi.OHighest

/-! # Concentration of the largest ball in an arbitrary metric space -/
open Real MeasureTheory Metric Filter Topology
namespace Astra.Orders
noncomputable section

lemma squeeze_orders {ι : Type} {l : Filter ι} {f : ι → ℝ} {d : ℝ} {D : ℝ → ℝ}
    (hd : Tendsto D atTop (𝓝 d))
    (h : ∀ q : ℝ, 1 < q → ∃ u v : ι → ℝ, Tendsto u l (𝓝 (D q/(q/(q-1)))) ∧
      Tendsto v l (𝓝 (D q)) ∧ (∀ᶠ r in l, u r ≤ f r ∧ f r ≤ v r)) :
    Tendsto f l (𝓝 d) := by
  have he := hd.div ratio_infinity one_ne_zero
  rw [div_one] at he
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨q,hq,haq⟩ := ((eventually_gt_atTop (1:ℝ)).and
      (he.eventually (eventually_gt_nhds ha))).exists
    obtain ⟨u,v,hu,_,H⟩ := h q hq
    filter_upwards [hu.eventually (eventually_gt_nhds haq),H] with r hr hr'
    exact hr.trans_le hr'.1
  obtain ⟨q,hq,hbq⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (hd.eventually (eventually_lt_nhds hb))).exists
  obtain ⟨u,v,_,hv,H⟩ := h q hq
  filter_upwards [hv.eventually (eventually_lt_nhds hbq),H] with r hr hr'
  exact hr'.2.trans_lt hr

theorem topAtom_limit {α : Type} [Fintype α] (A : Many.Alphabet α) (l : ℝ) :
    Tendsto (fun n : ℕ => -log (topAtom A l n)/n) atTop (𝓝 (hTop A l)) := by
  refine squeeze_orders (h_limit_infty A l) (fun q hq => ?_)
  have ht := Renyi.h_limit A l hq
  have hp : 0 < q/(q-1) := div_pos (by linarith) (sub_pos.mpr hq)
  refine ⟨_,_,ht.div_const _,ht,Eventually.of_forall fun n => ?_⟩
  obtain ⟨h1,h2⟩ := topAtom_sandwich A l hq n
  refine ⟨(div_le_iff₀' hp).mpr ?_,div_le_div_of_nonneg_right h1 (by positivity)⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (by positivity)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ] {q r d : ℝ}

/-- Concentration function at radius r. The center is unrestricted. -/
def heaviest (r : ℝ) := ⨆ x, μ.real (closedBall x r)

def HasFrostmanLimit (d : ℝ) :=
  Tendsto (fun r => log (heaviest μ r) / log r) (𝓝[>] 0) (𝓝 d)

omit [BorelSpace X] [SecondCountableTopology X] in
lemma le_heaviest (x : X) (r : ℝ) : μ.real (closedBall x r) ≤ heaviest μ r :=
  le_ciSup (f := fun z => μ.real (closedBall z r)) ⟨1,by rintro _ ⟨y,rfl⟩; exact measureReal_le_one⟩ x

omit [BorelSpace X] in
lemma heaviest_pos (hr : 0 < r) : 0 < heaviest μ r := by
  obtain ⟨x,h⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
  have hp := (Measure.mem_support_iff_forall _).mp h _ (closedBall_mem_nhds x hr)
  exact (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).trans_le (le_heaviest μ x r)

lemma moment_bound (hq : 1 < q) (r : ℝ) :
    moment μ q r ≤ heaviest μ r ^ (q-1) := by
  have hh := integral_mono (moment_integrable μ hq r) (integrable_const (μ := μ)
    (heaviest μ r ^ (q-1))) (fun x =>
      rpow_le_rpow measureReal_nonneg (le_heaviest μ x r) (sub_nonneg.mpr hq.le))
  simpa only [moment,integral_const,probReal_univ,one_smul] using hh

lemma ball_moment (hq : 1 < q) (x : X) (r : ℝ) :
    μ.real (closedBall x r) ^ q ≤ moment μ q (2*r) := by
  have hs : MeasurableSet (closedBall x r) := measurableSet_closedBall
  have hi := (integrable_const (μ := μ) (μ.real (closedBall x r)^(q-1))).indicator hs
  rw [power_step measureReal_nonneg hq]
  have he := integral_indicator_const (μ := μ) (μ.real (closedBall x r)^(q-1)) hs
  rw [smul_eq_mul] at he
  rw [← he]
  refine integral_mono hi (moment_integrable μ hq _) (fun y => ?_)
  by_cases hy : y ∈ closedBall x r
  · rw [Set.indicator_of_mem hy]
    refine rpow_le_rpow measureReal_nonneg (measureReal_mono ?_) (sub_nonneg.mpr hq.le)
    intro z hz
    rw [mem_closedBall,two_mul]
    exact (dist_triangle z x y).trans (add_le_add (mem_closedBall.mp hz)
      (by rw [dist_comm]; exact mem_closedBall.mp hy))
  rw [Set.indicator_of_notMem hy]
  exact rpow_nonneg measureReal_nonneg _

lemma heaviest_bound (hq : 1 < q) (hr : 0 < r) :
    heaviest μ r ^ q ≤ moment μ q (2*r) := by
  have h0 : 0 < q := by linarith
  have hp := (heaviest_pos μ hr).le
  have hn := (moment_pos μ hq (show 0 < 2*r by positivity)).le
  obtain ⟨y,_⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
  have : Nonempty X := ⟨y⟩
  rw [← Real.le_rpow_inv_iff_of_pos hp hn h0]
  exact ciSup_le fun x => (Real.le_rpow_inv_iff_of_pos measureReal_nonneg hn h0).mpr
    (ball_moment μ hq x r)

end
end Astra.Orders
