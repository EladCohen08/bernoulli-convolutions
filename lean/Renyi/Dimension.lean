import Renyi.SqZoom

/-! # The full correlation dimension theorem, including the exceptional algebraic bases -/
open Real MeasureTheory Filter Topology Metric
namespace Astra.Square
open Many (Alphabet law)
open Renyi (radius radius_pos)
noncomputable section

/-- Correlation dimension, as a genuine limit through all positive radii. -/
def HasCorrelationDimension (μ : Measure ℝ) (d : ℝ) : Prop :=
  Tendsto (fun r => log (correlation μ r) / log r) (𝓝[>] 0) (𝓝 d)

variable {β l : ℝ}

lemma zoom_exponent (hb : 1 < β) :
    Tendsto (fun n : ℕ => -log (3*radius β⁻¹ n) / n)
      atTop (𝓝 (log β)) := by
  let C := log (3 * (1/(1-β⁻¹)))
  have ht := tendsto_const_nhds (x := log β) (f := (atTop : Filter ℕ))
  have hh := ht.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C)
  rw [sub_zero] at hh
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show 3 * radius β⁻¹ n = 3*(1/(1-β⁻¹)) * (β⁻¹)^n by unfold radius; ring,
    log_mul (by positivity) (by positivity),log_pow,log_inv]
  change log β - C/n = -(C+_)/n
  field_simp
  ring

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α)

theorem dimension_of_scales (ha : |l| = β⁻¹) (hb : 1 < β)
    (hs : BoundedScales β (differences A)) :
    HasCorrelationDimension (law A l) (min 1 (Renyi.h A β⁻¹ 2 / log β)) := by
  have hy := Real.log_pos hb
  have h0 : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  have he : min 1 (Renyi.h A β⁻¹ 2 / log β) =
      min (log β) (Renyi.h A β⁻¹ 2) / log β := by
    rw [← min_div_div_right hy.le,div_self hy.ne']
  rw [he]
  refine zoom_limit (r := fun n => 3*radius β⁻¹ n) (f := correlation (law A l))
    (fun n => mul_pos (by norm_num) (radius_pos h0 hu n)) ?_ (correlation_mono _)
    (fun n => (Renyi.z_pos A _ _ n).trans_le (sampled_bounds A ha hb n).1) ?_
    (sampled_limit A ha hb hs) (zoom_exponent hb) hy
  · simpa only [mul_zero] using
      (tendsto_nhdsWithin_iff.mp (radius_limit h0 hu)).1.const_mul 3
  intro n
  refine (integral_mono (ball_integrable _ _) (integrable_const (1:ℝ))
    (fun _ => measureReal_le_one)).trans ?_
  simp

/-- There is no Pisot or Salem exclusion, sign, separation or digit
algebraicity hypothesis. The rate uses the exact finite laws. -/
theorem correlation_dimension (ha : |l| = β⁻¹) (hb : 1 < β) (halg : IsAlgebraic ℚ β) :
    HasCorrelationDimension (law A l) (min 1 (Renyi.h A β⁻¹ 2 / log β)) :=
  dimension_of_scales A ha hb (difference_scales A hb halg)

end
end Astra.Square
#print axioms Astra.Square.dimension_of_scales
#print axioms Astra.Square.correlation_dimension
