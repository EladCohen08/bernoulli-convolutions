import Renyi.MFLimits

/-! # Every potentially missing level is strictly inside the slope interval at a corner -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {h : ℝ≥0∞ → ℝ} {χ q a b : ℝ}

/-- A slope strictly inside a nontrivial interval of supporting slopes. -/
def InteriorSlope (P : ℝ → ℝ) (q a : ℝ) :=
  ∃ c e : ℝ, c < a ∧ a < e ∧ Supports P q c (c*q+P q) ∧ Supports P q e (e*q+P q)

lemma RegularProfile.interior_slope (H : RegularProfile h χ) (hq : 1 < q)
    (hs : Supports (metricPressure h χ) q a b) (hh : χ ≤ h 1)
    (ha : a < 1) (he : b = a*q+(1-q)) (hn : ¬ admissible h χ a b) :
    InteriorSlope (metricPressure h χ) q a := by
  have he' : metricPressure h χ q = 1-q := by linarith only [hs.1,he]
  have hd : discretePressure h χ q = 1-q := by
    rw [discretePressure,H.equal_at_corner hq hs he' ha,div_self H.pos.ne',mul_one]
  obtain ⟨t,ht,hb,ht'⟩ := H.bound_violation hs.2 hn
  have htq : t < q := by
    rcases lt_trichotomy t q with h|rfl|h
    · exact h
    · linarith only [hd,ht',he]
    linarith only [he,hb,mul_pos (sub_pos.mpr h) (sub_pos.mpr ha)]
  let c := -(discretePressure h χ q-discretePressure h χ t)/(q-t)
  have hc : c < a := (div_lt_iff₀ (sub_pos.mpr htq)).mpr (by linarith only [he,hd,ht'])
  refine ⟨c,1,hc,ha,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · intro r hr
    rw [he']
    rcases le_or_gt r q with hr'|hr'
    · linarith only [H.ambient_lower hh hr,
        mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr (hc.trans ha).le)]
    have hx := H.convex.slope_mono_adjacent (zero_lt_one.trans ht).le hr.le htq hr'
    have hy : -c ≤ (discretePressure h χ r-discretePressure h χ q)/(r-q) := by
      simpa only [c,neg_div,neg_neg] using hx
    rw [H.above (hq.trans hr')]
    linarith only [hd,(le_div_iff₀ (sub_pos.mpr hr')).mp hy,
      le_max_right (1-r) (discretePressure h χ r)]
  intro r hr
  linarith only [he',H.ambient_lower hh hr]

variable {P : ℝ → ℝ} {u : ℝ}

lemma Bounds.support_range (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P) (hq : 0 < q)
    (hs : Supports P q a b) : u ≤ a ∧ a ≤ firstSlope P := by
  constructor
  · by_contra! ha
    obtain ⟨t,he⟩ := exists_gt (max (0:ℝ) ((1-b)/(u-a)))
    obtain ⟨ht,he⟩ := max_lt_iff.mp he
    linarith only [hs.2 t ht,H.top t ht,(div_lt_iff₀ (sub_pos.mpr ha)).mp he]
  by_contra! ha
  have he : P 0 < b := by
    linarith only [hs.1,(div_le_iff₀ hq).mp (H.slope_le q hq),mul_lt_mul_of_pos_right ha hq]
  apply he.not_ge
  · have hd := (H.right_derivative hP).continuousWithinAt.mono Set.Ioi_subset_Ici_self
    have ht : Tendsto (fun t : ℝ => a*t+P t) (𝓝[>] 0) (𝓝 (P 0)) := by
      simpa using ((tendsto_const_nhds (x := a)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := (0:ℝ))))).add hd
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t h => hs.2 t h)

lemma Bounds.interior_range (H : Bounds P u) (hP : ConvexOn ℝ (Set.Ici 0) P)
    (hq : 0 < q) (hs : InteriorSlope P q a) : u < a ∧ a < firstSlope P := by
  obtain ⟨_,_,hc,he,hs,hs'⟩ := hs
  exact ⟨(H.support_range hP hq hs).1.trans_lt hc,he.trans_le (H.support_range hP hq hs').2⟩

end
end Astra.Multifractal
