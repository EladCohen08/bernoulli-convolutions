import Renyi.Information

/-! # Quantitative concentration of the observed local exponent -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical ENNReal
namespace Astra.Low
open Orders
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {s r q b d : ℝ}

def exponent (μ : Measure X) (r : ℝ) (x : X) :=
  log (μ.real (closedBall x r)) / log r

lemma Thick.markov (ht : Thick μ) (hr : 0 < r) (hu : r < 1) (q b : ℝ) :
    r^b * μ.real {x | (q-1) * exponent μ r x ≤ b} ≤ moment μ q r := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => rpow_nonneg measureReal_nonneg _)
    (ht.all_moments hr q).1 (r^b)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hr.le _)) h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  obtain ⟨a,ha,he⟩ := ht r hr
  filter_upwards [he] with x hx hh
  have hp := ha.trans_le hx
  have he' := (div_le_iff_of_neg (log_neg hr hu)).mp
    (show (q-1)*log (μ.real (closedBall x r)) / log r ≤ b from by
      rw [mul_div_assoc]; exact hh)
  exact (log_le_log_iff (rpow_pos_of_pos hr b) (rpow_pos_of_pos hp (q-1))).mp
    (by rwa [log_rpow hr,log_rpow hp])

lemma Thick.power_tail (ht : Thick μ) (he : HasLqDimension μ q d) (hb : b < (q-1)*d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real {x | (q-1)*exponent μ r x ≤ b} ≤ r^c := by
  obtain ⟨z,hz,hz'⟩ := exists_between hb
  refine ⟨z-b,sub_pos.mpr hz,?_⟩
  unfold HasLqDimension at he
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds,he.eventually (eventually_gt_nhds hz')] with r hr hu h1
  change 0 < r at hr
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hr b)
  refine (ht.markov hr hu q b).trans ?_
  rw [← rpow_add hr,add_sub_cancel]
  apply (log_le_log_iff (ht.all_moments hr q).2 (rpow_pos_of_pos hr _)).mp
  rw [log_rpow hr]
  exact ((lt_div_iff_of_neg (log_neg hr hu)).mp h1).le

lemma powers_together {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), r^a + r^b ≤ r^c := by
  let c := min a b / 2
  have hc : 0 < c := half_pos (lt_min ha hb)
  have ht : Tendsto (fun r : ℝ => r^c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hc.ne'] using
      ((continuous_rpow_const hc.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  refine ⟨c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds,ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))]
    with r hr hu h1
  change 0 < r at hr
  refine (add_le_add (rpow_le_rpow_of_exponent_ge hr hu.le (min_le_left a b))
    (rpow_le_rpow_of_exponent_ge hr hu.le (min_le_right a b))).trans ?_
  rw [show min a b = c+c by unfold c; ring,rpow_add hr]
  nlinarith [rpow_pos_of_pos hr c]

theorem Nearby.concentrates (h : Nearby μ s) (ht : Thick μ) :
    RandomSeries.Concentrates μ s := by
  intro ε hε
  obtain ⟨q,d,hq,hd,he⟩ := h.high (s-ε) (by linarith)
  obtain ⟨v,e,_,hv,he',hw⟩ := h.low (s+ε) (by linarith)
  obtain ⟨a,ha,h1⟩ := ht.power_tail he (mul_lt_mul_of_pos_left hd (sub_pos.mpr hq))
  obtain ⟨b,hb,h2⟩ := ht.power_tail hw (mul_lt_mul_of_neg_left he' (sub_neg.mpr hv))
  obtain ⟨c,hc,h3⟩ := powers_together ha hb
  refine ⟨c,hc,?_⟩
  filter_upwards [h1,h2,h3] with r ha' hb' hc'
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add ha' hb').trans hc'))
  intro x hx
  change ε ≤ |exponent μ r x - s| at hx
  rcases le_abs.mp hx with hx|hx
  · exact Or.inr (mul_le_mul_of_nonpos_left (by linarith) (sub_nonpos.mpr hv.le))
  exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hq.le))

end
end Astra.Low
#print axioms Astra.Low.Nearby.concentrates
