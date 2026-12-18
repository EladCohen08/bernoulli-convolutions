import Renyi.OBalls

/-! # Exact Rényi dimensions at all finite orders greater than one -/
open Real MeasureTheory Filter Topology
namespace Astra.Orders
open Square
open Many (Alphabet law)
open Renyi (radius radius_pos)
noncomputable section
variable {β q : ℝ}

lemma zoom_rate (hb : 1 < β) :
    Tendsto (fun n : ℕ => -log (514*radius β⁻¹ n) / n)
      atTop (𝓝 (log β)) := by
  let C := log (514 * (1/(1-β⁻¹)))
  have ht := tendsto_const_nhds (x := log β) (f := (atTop : Filter ℕ))
  have hh := ht.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C)
  rw [sub_zero] at hh
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show 514 * radius β⁻¹ n = 514*(1/(1-β⁻¹)) * (β⁻¹)^n by unfold radius; ring,
    log_mul (by positivity) (by positivity),log_pow,log_inv]
  change log β - C/n = -(C+_)/n
  field_simp
  ring

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α)

lemma sampled_rate (hb : 1 < β) (hq : 1 < q)
    (hh : Tendsto (fun n : ℕ => -log (coarse A β q n)/n) atTop
      (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q)))) :
    Tendsto (fun n : ℕ => -log (moment (law A β⁻¹) q (514*radius β⁻¹ n)) / n)
      atTop (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q))) := by
  have ht := hh.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log (11^q)))
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hh ?_ ?_
  · filter_upwards with n
    have h := sampled_moment A hb hq n
    have hp := coarse_pos A β q n
    have he := log_le_log (hp.trans_le h.1) h.2
    rw [log_mul (by positivity) hp.ne'] at he
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [he]) (by positivity)
  filter_upwards with n
  exact div_le_div_of_nonneg_right
    (neg_le_neg (log_le_log (coarse_pos A β q n) (sampled_moment A hb hq n).1)) (by positivity)

theorem dimension_of_rate (hb : 1 < β) (hq : 1 < q)
    (hs : Tendsto (fun n : ℕ => -log (coarse A β q n)/n) atTop
      (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q)))) :
    HasLqDimension (law A β⁻¹) q (min 1 (Renyi.h A β⁻¹ q / log β)) := by
  have hy := Real.log_pos hb
  have h0 : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  have he : min 1 (Renyi.h A β⁻¹ q / log β) =
      min (log β) (Renyi.h A β⁻¹ q) / log β := by
    rw [← min_div_div_right hy.le,div_self hy.ne']
  unfold HasLqDimension
  rw [he,← mul_div_assoc]
  refine zoom_limit (r := fun n => 514*radius β⁻¹ n) (f := moment (law A β⁻¹) q)
    (fun n => mul_pos (by norm_num) (radius_pos h0 hu n)) ?_ (moment_mono _ hq)
    (fun n => (coarse_pos A _ _ n).trans_le (sampled_moment A hb hq n).1)
    (fun _ => moment_one _ hq _) (sampled_rate A hb hq hs) (zoom_rate hb) hy
  simpa only [mul_zero] using
    (tendsto_nhdsWithin_iff.mp (radius_limit h0 hu)).1.const_mul 514

theorem dimension_of_occasional (hb : 1 < β) (hq : 1 < q) (hs : Occasional A β) :
    HasLqDimension (law A β⁻¹) q (min 1 (Renyi.h A β⁻¹ q / log β)) :=
  dimension_of_rate A hb hq (exact_rate A hb hq hs)

/-- All positive real contractions with algebraic reciprocal. Digit coincidences
and arbitrary real translations are allowed, without a separation hypothesis. -/
theorem algebraic_dimension (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hq : 1 < q) :
    HasLqDimension (law A β⁻¹) q (min 1 (Renyi.h A β⁻¹ q / log β)) := by
  have : Nonempty α := ⟨A.left⟩
  exact dimension_of_occasional A hb hq (occasional_of_bounded hb (algebraic_scales A.d hb ha))

end
end Astra.Orders
#print axioms Astra.Orders.dimension_of_occasional
#print axioms Astra.Orders.algebraic_dimension
