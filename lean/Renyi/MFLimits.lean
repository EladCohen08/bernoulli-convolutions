import Renyi.MFRange

/-! # Both asymptotic slopes and the endpoint intercepts -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {P : ℝ → ℝ} {u : ℝ}

lemma Bounds.right_derivative (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P) :
    HasDerivWithinAt P (-firstSlope P) (Set.Ici 0) 0 := by
  have he : Set.Ici (0:ℝ) \ {0} = Set.Ioi (0:ℝ) := by
    ext x
    simp [lt_iff_le_and_ne,ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope,he]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,sub_zero,← neg_sub (P 0),neg_div]
    exact hc.trans_le (neg_le_neg (H.slope_le t ht))
  intro c hc
  obtain ⟨t,ht,h⟩ := below_first (neg_lt.mp hc)
  have hs : slope P 0 t < c := by
    rw [slope_def_field,sub_zero,div_lt_iff₀ ht]
    linarith only [h]
  have hm := hP.slope_mono (show (0:ℝ) ∈ Set.Ici 0 from (le_refl (0:ℝ)))
  rw [he] at hm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with r hr hr'
  exact (hm hr ht (le_of_lt hr')).trans_lt hs

lemma Bounds.first_value (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P) :
    spectrumValue P (firstSlope P) = P 0 := by
  have hd := (H.right_derivative hP).continuousWithinAt.mono Set.Ioi_subset_Ici_self
  have ht : Tendsto (fun t : ℝ => firstSlope P*t+P t) (𝓝[>] 0) (𝓝 (P 0)) := by
    simpa using ((tendsto_const_nhds (x := firstSlope P)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := (0:ℝ))))).add hd
  refine le_antisymm (ge_of_tendsto ht ?_) (le_ciInf ?_)
  · exact eventually_mem_nhdsWithin.mono fun t h => H.value_le H.order t h
  intro t
  linarith only [(div_le_iff₀ t.prop).mp (H.slope_le t t.prop)]

lemma Bounds.decreasing (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : u*t + P t ≤ u*s + P s := by
  let G := fun x : ℝ => u*x+P x
  have hc : ConvexOn ℝ (Set.Ici 0) G :=
    ((convexOn_id (convex_Ici _)).smul H.lo).add hP
  change G t ≤ G s
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  by_contra! h
  let k := (G t-G s)/(t-s)
  have hk : 0 < k := div_pos (sub_pos.mpr h) (sub_pos.mpr hst)
  obtain ⟨r,hr⟩ := exists_gt (max t (t+(1-G t)/k))
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp hr
  have hr0 := (hs.trans hst).trans hr
  have hh : k ≤ (G r-G t)/(r-t) := hc.slope_mono_adjacent hs.le hr0.le hst hr
  have hh' : G r ≤ 1 := H.top r hr0
  linarith only [(le_div_iff₀ (sub_pos.mpr hr)).mp hh,hh',
    (div_lt_iff₀ hk).mp (show (1-G t)/k < r-t by linarith only [hr'])]

lemma Bounds.last_value (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P) :
    Tendsto (fun t : ℝ => u*t + P t) atTop (𝓝 (spectrumValue P u)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hc.trans_le (H.value_le le_rfl t ht)
  intro c hc
  obtain ⟨t,ht,he⟩ := value_near hc
  filter_upwards [eventually_ge_atTop t] with r hr
  exact (H.decreasing hP ht hr).trans_lt he

lemma Bounds.tail_slope (H : Bounds P u) :
    Tendsto (fun t : ℝ => -P t/t) atTop (𝓝 u) := by
  have hl := tendsto_const_nhds (x := u) (f := (atTop : Filter ℝ))
  have hb : Tendsto (fun t : ℝ => u-1/t) atTop (𝓝 u) := by
    simpa [one_div] using hl.sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hl ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [H.top t ht]
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (div_le_iff₀ ht).mpr (by linarith only [H.bottom t ht])

end
end Astra.Multifractal
