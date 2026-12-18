import Many.Product

open MeasureTheory Filter Real
open scoped Classical Topology
namespace Astra.Many
open Information
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)
variable [MeasurableSpace α] [MeasurableSingletonClass α]

open Analysis Finset
variable {lam : ℝ} (hl : 0 < lam) (hl' : lam < 1)


set_option maxHeartbeats 600000 in
include hl hl' in
theorem concat (n : ℕ) :
    law A lam = ((law A lam).map (fun x => lam^n * x)) ∗
      ((seqLaw A).map (partialSum A lam n)) := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [charFun_conv,charFun_map_mul,charFun_partSum A,mul_comm]
  have ht := tendsto_prod_charFun A hl.le hl'
  refine tendsto_nhds_unique ((ht t).comp (tendsto_add_atTop_nat n))
    (((ht (lam^n*t)).const_mul (∏ i ∈ range n, factor A (t * lam^i))).congr ?_)
  intro m
  simp only [Function.comp_apply]
  rw [Nat.add_comm m n,prod_range_add]
  apply congrArg (fun z => (∏ i ∈ range n, factor A (t * lam^i)) * z)
  exact prod_congr rfl fun i _ => by rw [pow_add]; apply congrArg (factor A); ring

include hl hl' in
theorem support_bound :
    ∀ᵐ x ∂law A lam, |x| ≤ 1 / (1-lam) := by
  refine ae_map_iff (measurable_series A lam).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const) |>.mpr ?_
  filter_upwards with ω
  have he : HasSum (fun i : ℕ => lam^i) (1 / (1-lam)) := by
    simpa only [one_div] using hasSum_geometric_of_lt_one hl.le hl'
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded he
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hl.le _),
    abs_of_nonneg (A.lo _)]
  exact mul_le_of_le_one_right (pow_nonneg hl.le _) (A.hi _)

include hl hl' in
theorem smoothed_concat (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    smooth (law A lam) phi r x =
      mix (law A lam) 1 (lam^n) (smear (prefixTest A lam n) phi r) x := by
  let g := fun t => r⁻¹ * phi ((x-t)/r)
  have hg : Continuous g := by unfold g; have := phi_cont; fun_prop
  obtain ⟨M,hM,ht⟩ := phi_tail
  have hi : Integrable g (law A lam) := by
    refine (integrable_const (μ := law A lam) (r⁻¹*M)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with t
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left ((ht _).trans (mul_le_of_le_one_right hM.le
      (pow_le_one₀ (bell_pos _).le (bell_le _)))) (by positivity)
  change (∫ t, g t ∂law A lam) = _
  rw [concat A hl hl' n] at hi
  conv_lhs => rw [concat A hl hl' n, integral_conv hi]
  have he (y : ℝ) : (∫ z, g (y+z) ∂(seqLaw A).map (partialSum A lam n)) =
      smear (prefixTest A lam n) phi r (x-y) := by
    rw [prefix_integral A lam n (fun z => g (y+z)) (hg.comp (continuous_const.add continuous_id')).measurable,
      smear,← (prefix_atomic A lam n).const_mul]
    apply congrArg _
    ext z
    simp [testAt,g,sub_sub]
  simp_rw [he]
  rw [integral_map (f := fun y => smear (prefixTest A lam n) phi r (x-y)) (by fun_prop)
    (((smear_cont _ (prefix_atomic A lam n) phi_cont r).comp
      (continuous_const.sub continuous_id')).aestronglyMeasurable)]
  simp [mix]

include hl hl' in
theorem band_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    smooth (law A lam) phi (r/2) x - smooth (law A lam) phi r x =
      mix (law A lam) 1 (lam^n) (smear (prefixTest A lam n) psi r) x := by
  have hF := prefix_atomic A lam n
  rw [smoothed_concat A hl hl' n (half_pos hr),smoothed_concat A hl hl' n hr,
    psi_difference hF]
  simp only [mix,Pi.sub_apply,mul_sub]
  exact (integral_sub (mix_int (signal_phi hF (half_pos hr)) (integrable_const _) _ _)
    (mix_int (signal_phi hF hr) (integrable_const _) _ _)).symm

end
end Astra.Many
#print axioms Astra.Many.band_eq
