import Renyi.OFrostman

/-! # The optimal uniform ball exponent, including the infinite-order endpoint -/
open Real MeasureTheory Metric Filter Topology
namespace Astra.Orders
open Many (Alphabet law)
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ] {d s : ℝ}

theorem frostman_of_orders {D : ℝ → ℝ} (hd : Tendsto D atTop (𝓝 d))
    (h : ∀ q, 1 < q → HasLqDimension μ q (D q)) : HasFrostmanLimit μ d := by
  refine squeeze_orders hd fun q hq => ?_
  have hp := sub_pos.mpr hq
  have h0 : 0 < q := by linarith
  have hi := h q hq
  have h1 := (hi.scale (show (0:ℝ) < 2 by norm_num)).div_const q
  rw [show (q-1)*D q / q = D q/(q/(q-1)) by field_simp] at h1
  have h2 := hi.div_const (q-1)
  rw [mul_div_cancel_left₀ _ hp.ne'] at h2
  refine ⟨_,_,h1,h2,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hu
  have hr' : 0 < r := hr
  have ht := heaviest_pos μ hr'
  have hL := Proximity.log_flip (rpow_pos_of_pos ht _) (heaviest_bound μ hq hr') hr' hu
  have hR := Proximity.log_flip (moment_pos μ hq hr') (moment_bound μ hq r) hr' hu
  rw [log_rpow ht,mul_div_assoc] at hL hR
  exact ⟨(div_le_iff₀' h0).mpr hL,(le_div_iff₀' hp).mpr hR⟩

omit [BorelSpace X] [SecondCountableTopology X] in
theorem HasFrostmanLimit.uniform (h : HasFrostmanLimit μ d) (hs : s < d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, μ.real (closedBall x r) ≤ r^s := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds,h.eventually (eventually_gt_nhds hs)] with r hr hu he x
  have hr' : 0 < r := hr
  apply (le_heaviest μ x r).trans
  rcases le_or_gt (heaviest μ r) 0 with h0|h0
  · exact h0.trans (rpow_pos_of_pos hr' _).le
  rw [← log_le_log_iff h0 (rpow_pos_of_pos hr' _),log_rpow hr']
  exact ((lt_div_iff_of_neg (log_neg hr' hu)).mp he).le

omit [BorelSpace X] in
theorem HasFrostmanLimit.failure (h : HasFrostmanLimit μ d) (hs : d < s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ x, r^s < μ.real (closedBall x r) := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds,h.eventually (eventually_lt_nhds hs)] with r hr hu he
  have hr' : 0 < r := hr
  have ht := heaviest_pos μ hr'
  have hL : r^s < heaviest μ r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hr' _) ht,log_rpow hr']
    exact (div_lt_iff_of_neg (log_neg hr' hu)).mp he
  by_contra! hn
  obtain ⟨x,_⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
  have : Nonempty X := ⟨x⟩
  exact hL.not_ge (ciSup_le hn)

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l ρ : ℝ}

/-- Saturation at ambient dimension one. All nonzero real contractions are allowed. -/
theorem real_frostman (hl : l ≠ 0) (hu : |l| < 1) :
    HasFrostmanLimit (law A l) (min 1 (hTop A l / log |l|⁻¹)) :=
  frostman_of_orders _ (tendsto_const_nhds.min ((h_limit_infty A l).div_const _))
    (fun _ => signed_dimension A hl hu)

/-- The corresponding planar statement in the Euclidean metric. -/
theorem imaginary_frostman (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    HasFrostmanLimit (Planar.law A (ρ*Complex.I))
      (2 * min 1 (hTop A (-(ρ^2))/log (ρ^2)⁻¹)) :=
  frostman_of_orders _
    ((tendsto_const_nhds.min ((h_limit_infty A (-(ρ^2))).div_const _)).const_mul 2)
    (fun _ => imaginary_dimension A h hu)

end
end Astra.Orders
#print axioms Astra.Orders.real_frostman
#print axioms Astra.Orders.imaginary_frostman
#print axioms Astra.Orders.topAtom_limit
