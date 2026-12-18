import Renyi.CRapid

/-! # Convolution and dilation with logarithmically weighted Fourier energy -/
open MeasureTheory Real
open scoped MeasureTheory
namespace Astra.Regularity
open Square

noncomputable section
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}

lemma log_scale (hc : c ≠ 0) (t : ℝ) :
    1+log (2+|t|) ≤ (1+log (1+|c|⁻¹)) * (1+log (2+|c*t|)) := by
  have hp := abs_pos.mpr hc
  have hh : 2+|t| ≤ (1+|c|⁻¹) * (2+|c*t|) := by
    rw [abs_mul,add_mul,mul_add |c|⁻¹,← mul_assoc |c|⁻¹,inv_mul_cancel₀ hp.ne']
    linarith [mul_nonneg hp.le (abs_nonneg t),inv_pos.mpr hp]
  have hl := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at hl
  linarith [mul_nonneg (log_nonneg (le_add_of_nonneg_right (inv_pos.mpr hp).le))
    (log_nonneg (show 1 ≤ 2+|c*t| by linarith [abs_nonneg (c*t)]))]

lemma scaled_energy (h : LogEnergy μ) (hc : c ≠ 0) :
    LogEnergy (μ.map (fun x => c*x)) := by
  intro s
  obtain ⟨k,hk⟩ := exists_nat_gt s
  have he := ((h k).comp_mul_left' hc).const_mul ((1+log (1+|c|⁻¹))^k)
  have ht : Continuous (fun x => (1+log (2+|x|))^s * ‖charFun (μ.map (fun y => c*y)) x‖^2) :=
    (continuous_logWeight s).mul (continuous_charFun.norm.pow 2)
  refine he.mono' ht.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h1 := logWeight_one t
  have hp := zero_lt_one.trans_le h1
  rw [charFun_map_mul,Real.norm_of_nonneg (by positivity),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (Real.rpow_le_rpow_of_exponent_le h1 hk.le).trans ?_
  rw [Real.rpow_natCast,Real.rpow_natCast,← mul_pow]
  exact pow_le_pow_left₀ hp.le (log_scale hc _) _

lemma weight_continuous (k : ℕ) : Continuous (cost k) := by
  unfold cost
  fun_prop (disch := intros; positivity)

theorem log_product (h : LogEnergy μ) (h' : LogEnergy ν) : RapidFourier (μ ∗ ν) := by
  intro k
  have ht : Continuous (fun t => cost k t * ‖charFun (μ ∗ ν) t‖) :=
    (weight_continuous k).mul continuous_charFun.norm
  refine ((h k).add (h' k)).mono' ht.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hn : 0 ≤ cost k t := zero_le_one.trans (cost_ge _ _)
  change ‖cost k t * ‖charFun (μ ∗ ν) t‖‖ ≤ _
  rw [charFun_conv,norm_mul (charFun μ t),Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply,rpow_natCast,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hn
  nlinarith [sq_nonneg (‖charFun μ t‖ - ‖charFun ν t‖),sq_nonneg ‖charFun μ t‖,
    sq_nonneg ‖charFun ν t‖]

theorem continuous_product (h : LogEnergy μ) (h' : LogEnergy ν) (ha : ν ≪ volume) :
    RapidDensity (μ ∗ ν) :=
  (log_product h h').density (Measure.conv_absolutelyContinuous ha)

end
end Astra.Regularity
#print axioms Astra.Regularity.continuous_product
