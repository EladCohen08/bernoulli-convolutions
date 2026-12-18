import Astra.FilteredPrefix
import Astra.Density.Main

/-! # Joining the prefix and independently scaled tail

The characteristic function identifies the convolution of the two
measures. The two analytic smoothings then differ by exactly the
convolution estimated in FilteredPrefix.
-/
open Filter MeasureTheory Real Finset
open scoped Topology
namespace Astra.Analysis
open Astra.Information Astra.Density
noncomputable section

variable {lam p : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    (hp : 0 < p) (hp' : p < 1)

set_option maxHeartbeats 600000 in
include hl hl' hp hp' in
theorem concat (n : ℕ) :
    bernoulliConv lam p = ((bernoulliConv lam p).map (fun x => lam^n * x)) ∗
      ((bitsMeasure p).map (partSum lam n)) := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [charFun_conv,charFun_map_mul,charFun_partSum hp.le hp'.le,mul_comm]
  have ht := tendsto_prod_charFun hl.le hl' hp.le hp'.le
  refine tendsto_nhds_unique ((ht t).comp (tendsto_add_atTop_nat n))
    (((ht (lam^n*t)).const_mul (∏ i ∈ range n, fac p (t * lam^i))).congr ?_)
  intro m
  simp only [Function.comp_apply]
  rw [Nat.add_comm m n,prod_range_add]
  apply congrArg (fun z => (∏ i ∈ range n, fac p (t * lam^i)) * z)
  exact prod_congr rfl fun i _ => by rw [pow_add]; apply congrArg (fac p); ring

include hl hl' in
theorem support_bound (p : ℝ) :
    ∀ᵐ x ∂bernoulliConv lam p, |x| ≤ 1 / (1-lam) := by
  refine ae_map_iff (measurable_bcSum hl.le hl').aemeasurable
    (measurableSet_le (by fun_prop) measurable_const) |>.mpr ?_
  filter_upwards with ω
  have he : HasSum (fun i : ℕ => lam^i) (1 / (1-lam)) := by
    simpa only [one_div] using hasSum_geometric_of_lt_one hl.le hl'
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded he
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hl.le _),
    abs_of_nonneg (dig_nonneg _)]
  exact mul_le_of_le_one_right (pow_nonneg hl.le _) (dig_le_one _)

include hl hl' hp hp' in
theorem smoothed_concat (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    smooth (bernoulliConv lam p) phi r x =
      mix (bernoulliConv lam p) 1 (lam^n) (smear (prefixLaw hp hp' lam n) phi r) x := by
  let g := fun t => r⁻¹ * phi ((x-t)/r)
  have hg : Continuous g := by unfold g; have := phi_cont; fun_prop
  obtain ⟨M,hM,ht⟩ := phi_tail
  have hi : Integrable g (bernoulliConv lam p) := by
    refine (integrable_const (μ := bernoulliConv lam p) (r⁻¹*M)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with t
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left ((ht _).trans (mul_le_of_le_one_right hM.le
      (pow_le_one₀ (bell_pos _).le (bell_le _)))) (by positivity)
  change (∫ t, g t ∂bernoulliConv lam p) = _
  rw [concat hl hl' hp hp' n] at hi
  conv_lhs => rw [concat hl hl' hp hp' n, integral_conv hi]
  have he (y : ℝ) : (∫ z, g (y+z) ∂(bitsMeasure p).map (partSum lam n)) =
      smear (prefixLaw hp hp' lam n) phi r (x-y) := by
    rw [prefix_integral hp hp' lam n (fun z => g (y+z)) (hg.comp (continuous_const.add continuous_id')).measurable,
      smear,← (prefix_atomic hp hp' lam n).const_mul]
    apply congrArg _
    ext z
    simp [testAt,g,sub_sub]
  simp_rw [he]
  rw [integral_map (f := fun y => smear (prefixLaw hp hp' lam n) phi r (x-y)) (by fun_prop)
    (((smear_cont _ (prefix_atomic hp hp' lam n) phi_cont r).comp
      (continuous_const.sub continuous_id')).aestronglyMeasurable)]
  simp [mix]

include hl hl' hp hp' in
theorem band_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    smooth (bernoulliConv lam p) phi (r/2) x - smooth (bernoulliConv lam p) phi r x =
      mix (bernoulliConv lam p) 1 (lam^n) (smear (prefixLaw hp hp' lam n) psi r) x := by
  have hF := prefix_atomic hp hp' lam n
  rw [smoothed_concat hl hl' hp hp' n (half_pos hr),smoothed_concat hl hl' hp hp' n hr,
    psi_difference hF]
  simp only [mix,Pi.sub_apply,mul_sub]
  exact (integral_sub (mix_int (signal_phi hF (half_pos hr)) (integrable_const _) _ _)
    (mix_int (signal_phi hF hr) (integrable_const _) _ _)).symm

end
end Astra.Analysis
#print axioms Astra.Analysis.band_eq
