import Renyi.RVWitness

/-! # Recovering the exact local dimension at a typical point for length -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x a b : ℝ}

lemma length_null {s : Set ℝ} (hs : dimH s < 1) : volume s = 0 := by
  apply measure_zero_of_dimH_lt (d := 1) _ (by simpa using hs)
  rw [NNReal.coe_one,hausdorffMeasure_real]

omit [IsProbabilityMeasure μ] in
lemma LengthAccess.all (H : LengthAccess μ a) :
    ∀ᵐ x ∂volume.restrict μ.support, ∀ c : ℝ, a < c → Access μ x c := by
  have h : ∀ᵐ x ∂volume.restrict μ.support, ∀ n : ℕ, Access μ x (a+1/((n:ℝ)+1)) :=
    ae_all_iff.mpr fun n => H.2 _ (by exact lt_add_of_pos_right _ (by positivity))
  filter_upwards [h] with x hx
  intro c hc
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  filter_upwards [hx n,eventually_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr h0 h1
  exact (rpow_le_rpow_of_exponent_ge h0 h1.le
    (by linarith : a+1/((n:ℝ)+1) ≤ c)).trans hr

lemma LengthAccess.level (H : LengthAccess μ a) (hm : Low.Thick μ) {D : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasLqDimension μ t (D t))
    (hs : Sharp (fun t => (1-t)*D t) a 1) :
    ∀ᵐ x ∂volume.restrict μ.support, x ∈ Multifractal.level μ a := by
  have hv : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∉ heavy μ (a-1/((n:ℝ)+1)) := by
    rw [ae_all_iff]
    intro n
    obtain ⟨t,ht,he⟩ := hs (a-1/((n:ℝ)+1)) (by linarith [show 0 < 1/((n:ℝ)+1) by positivity])
    have hz := length_null ((dim_heavy hm ht.le (hd t ht) _).trans_lt (ENNReal.ofReal_lt_one.mpr he))
    exact ae_iff.mpr (by simpa using hz)
  filter_upwards [H.all,ae_restrict_of_ae hv] with x hx hx' using level_of_bounds hx hx'

omit [IsProbabilityMeasure μ] in
lemma access_at_level (hx : x ∈ Multifractal.level μ a) (hb : a < b) : Access μ x b := by
  filter_upwards [hx.2.eventually (eventually_lt_nhds hb),eventually_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr h0 h1
  rw [← Real.log_le_log_iff (rpow_pos_of_pos h0 _) (hx.1 r h0),log_rpow h0]
  exact ((div_lt_iff_of_neg (log_neg h0 h1)).mp hr).le

lemma accessible_of_ac (h : Spread μ) (hac : μ ≪ volume)
    (hd : RandomSeries.ExactDimensional μ a) (hb : a ≤ b) : LengthAccess μ b := by
  refine ⟨support_positive hac,fun c hc => ?_⟩
  apply (show volume.restrict μ.support ≪ μ from h).ae_le
  filter_upwards [hd,show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx hs
  apply access_at_level (a := a) _ (hb.trans_lt hc)
  refine ⟨fun r hr => ?_,hx⟩
  have h' := (Measure.mem_support_iff_forall x).mp hs _ (closedBall_mem_nhds _ hr)
  exact ENNReal.toReal_pos h'.ne' (measure_ne_top _ _)

end
end Astra.Scenery
