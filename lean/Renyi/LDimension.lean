import Renyi.LZero

/-! # Dimensions by ball moments for orders in the half-open interval [0,1) -/
open Real Filter Topology MeasureTheory Metric
open scoped Classical
namespace Astra.Low
open Square Orders
open Renyi (radius radius_pos)
open Many (Alphabet law)
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {r s q β : ℝ}

lemma Thick.order_anti (h : Thick μ) (hr : 0 < r) (hq : q ≤ s) (hu : s ≤ 1) :
    moment μ s r ≤ moment μ q r := by
  obtain ⟨a,ha,he⟩ := h r hr
  refine integral_mono_ae (h.integrable hr hu) (h.integrable hr (hq.trans hu)) ?_
  filter_upwards [he] with x hx
  exact rpow_le_rpow_of_exponent_ge (ha.trans_le hx) measureReal_le_one (by linarith)

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α)

lemma sampled_positive (hb : 1 < β) (hq : 0 < q) (hu : q ≤ 1) :
    Tendsto (fun n : ℕ => log (moment (law A β⁻¹) q (514*radius β⁻¹ n))/n)
      atTop (𝓝 (pressure A β q)) := by
  have hh := exact_rate A hb hq.le hu
  have ht := hh.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log (2*toll q)))
  rw [sub_zero] at ht
  have hp (n) := zero_lt_one.trans_le ((thick_inv A hb).one_le
    (mul_pos (by norm_num : (0:ℝ) < 514)
    (radius_pos (by positivity : 0 < β⁻¹) (inv_lt_one_of_one_lt₀ hb) n)) hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hh ?_ ?_
  · filter_upwards with n
    have he := log_le_log (coarse_pos A β q n) ((sampled_bounds A hb hu n).2 hq)
    rw [log_mul (mul_pos (by norm_num) (toll_pos q)).ne' (hp n).ne'] at he
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [he]) (by positivity)
  filter_upwards with n
  exact div_le_div_of_nonneg_right
    (log_le_log (hp n) (sampled_bounds A hb hu n).1) (by positivity)

lemma sampled_low (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Tendsto (fun n : ℕ => log (moment (law A β⁻¹) q (514*radius β⁻¹ n))/n)
      atTop (𝓝 (pressure A β q)) := by
  rcases hq.eq_or_lt with rfl|hq'
  · have hr (n) := mul_pos (by norm_num : (0:ℝ) < 514)
      (radius_pos (by positivity : 0 < β⁻¹) (inv_lt_one_of_one_lt₀ hb) n)
    have h := thick_inv A hb
    refine tendsto_order.mpr ⟨fun b hh => ?_,fun b hh => ?_⟩
    · obtain ⟨s,hs,hs',he⟩ := approximate_zero A hb hh
      filter_upwards [(sampled_positive A hb hs hs').eventually (eventually_gt_nhds he)] with n hn
      exact hn.trans_le (div_le_div_of_nonneg_right
        (log_le_log (zero_lt_one.trans_le (h.one_le (hr n) hs'))
        (h.order_anti (hr n) hs.le hs')) (by positivity))
    filter_upwards [upper A hb le_rfl hu hh] with n hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_le_log (zero_lt_one.trans_le (h.one_le (hr n) hu))
        (sampled_bounds A hb hu n).1) (by positivity)) hn
  exact sampled_positive A hb hq' hu

lemma low_exponent (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Tendsto (fun r => log (moment (law A β⁻¹) q r) / log r)
      (𝓝[>] 0) (𝓝 (-(pressure A β q / log β))) := by
  have hu' := inv_lt_one_of_one_lt₀ hb
  have h0 : 0 < β⁻¹ := by positivity
  have h := thick_inv A hb
  have hr (n) := mul_pos (by norm_num : (0:ℝ) < 514) (radius_pos h0 hu' n)
  have ht : Tendsto (fun n => 514*radius β⁻¹ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nhdsWithin_iff.mp (radius_limit h0 hu')).1.const_mul 514
  have he (n) : reciprocal (law A β⁻¹) q (514*radius β⁻¹ n) =
      (moment (law A β⁻¹) q (514*radius β⁻¹ n))⁻¹ := ite_eq_left (hr n)
  have hp (n) := h.one_le (hr n) hu
  have hh := zoom_limit hr ht (h.reciprocal_mono hu)
    (fun n => (he n).symm ▸ inv_pos.mpr (zero_lt_one.trans_le (hp n)))
    (fun n => (he n).symm ▸ inv_le_one_of_one_le₀ (hp n))
    (x := pressure A β q) (by simpa only [he,log_inv,neg_neg] using sampled_low A hb hq hu)
    (zoom_rate hb) (log_pos hb)
  refine hh.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  rw [reciprocal,ite_eq_left hr',log_inv,neg_div,neg_neg]

theorem positive_dimension (hb : 1 < β) (hq : 0 ≤ q) (hu : q < 1) :
    HasLqDimension (law A β⁻¹) q (pressure A β q / ((1-q)*log β)) := by
  unfold HasLqDimension
  have hh : (q-1) * (pressure A β q / ((1-q)*log β)) = -(pressure A β q / log β) := by
    have h1 := log_pos hb
    have h2 := sub_pos.mpr hu
    field_simp
    ring
  rw [hh]
  exact low_exponent A hb hq hu.le

end
end Astra.Low
#print axioms Astra.Low.positive_dimension
