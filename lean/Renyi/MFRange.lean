import Renyi.MFEndProfile

/-! # The Legendre transform on the entire closed interval of slopes -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {P : ℝ → ℝ} {u a c : ℝ}

/-- Negative right derivative at zero, via the extremal secant. -/
def firstSlope (P : ℝ → ℝ) := ⨆ t : Set.Ioi (0 : ℝ), (P 0 - P t) / (t : ℝ)

/-- Legendre transform using only the positive orders. Used for a ≥ u. -/
def spectrumValue (P : ℝ → ℝ) (a : ℝ) := ⨅ t : Set.Ioi (0 : ℝ), a * (t : ℝ) + P t

lemma Bounds.slope_le (H : Bounds P u) (t : ℝ) (ht : 0 < t) :
    (P 0 - P t)/t ≤ firstSlope P := by
  obtain ⟨K,hK⟩ := H.left
  have hb : BddAbove (Set.range (fun t : Set.Ioi (0:ℝ) => (P 0 - P t)/(t:ℝ))) := by
    refine ⟨K,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (div_le_iff₀ s.prop).mpr (by linarith only [hK s s.prop])
  exact le_ciSup hb (⟨t,ht⟩ : Set.Ioi (0:ℝ))

lemma below_first (hc : c < firstSlope P) : ∃ t : ℝ, 0 < t ∧ c*t+P t < P 0 := by
  contrapose! hc
  apply ciSup_le
  intro t
  exact (div_le_iff₀ t.prop).mpr (by linarith only [hc t t.prop])

lemma Bounds.order (H : Bounds P u) : u ≤ firstSlope P := by
  by_contra! h
  obtain ⟨t,he⟩ := exists_gt (max (0:ℝ) ((1-P 0)/(u-firstSlope P)))
  obtain ⟨ht,he⟩ := max_lt_iff.mp he
  linarith only [(div_le_iff₀ ht).mp (H.slope_le t ht),H.top t ht,
    (div_lt_iff₀ (sub_pos.mpr h)).mp he]

lemma Bounds.negative (H : Bounds P u) (ha : a < u) :
    ∃ t : ℝ, 0 < t ∧ a*t+P t < 0 := by
  obtain ⟨t,he⟩ := exists_gt (max (0:ℝ) (1/(u-a)))
  obtain ⟨ht,he⟩ := max_lt_iff.mp he
  exact ⟨t,ht,by linarith only [H.top t ht,(div_lt_iff₀ (sub_pos.mpr ha)).mp he]⟩

lemma Bounds.value_le (H : Bounds P u) (ha : u ≤ a) (t : ℝ) (ht : 0 < t) :
    spectrumValue P a ≤ a*t+P t := by
  have hb : BddBelow (Set.range (fun t : Set.Ioi (0:ℝ) => a*(t:ℝ)+P t)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (H.bottom s s.prop).trans (add_le_add (mul_le_mul_of_nonneg_right ha s.prop.le) le_rfl)
  exact ciInf_le hb (⟨t,ht⟩ : Set.Ioi (0:ℝ))

lemma value_near (hc : spectrumValue P a < c) :
    ∃ t : ℝ, 0 < t ∧ a*t+P t < c := by
  contrapose! hc
  exact le_ciInf (fun t => hc t t.prop)

lemma Bounds.boundary (H : Bounds P u) (ha : u ≤ a) (ha' : a ≤ firstSlope P) :
    Boundary P a (spectrumValue P a) := by
  refine ⟨H.value_le ha,fun _ => value_near,?_⟩
  intro c hc
  rcases le_or_gt (P 0) (spectrumValue P a) with hb|hb
  · obtain ⟨t,ht,he⟩ := below_first (hc.trans_le ha')
    exact ⟨t,ht,he.trans_le hb⟩
  obtain ⟨K,hK⟩ := H.left
  obtain ⟨y,hy,hy'⟩ := exists_between hb
  have hh : ∀ᶠ t : ℝ in 𝓝 0, y < (a-K)*t + P 0 :=
    ((show Continuous (fun t : ℝ => (a-K)*t + P 0) by fun_prop).tendsto 0).eventually
      (eventually_gt_nhds (by simpa using hy'))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨t,ht,he⟩ := value_near (lt_min hy
    (lt_add_of_pos_right (spectrumValue P a) (mul_pos (sub_pos.mpr hc) hδ)))
  obtain ⟨he,he'⟩ := lt_min_iff.mp he
  have hle : δ ≤ t := by
    by_contra! hl
    have h := hδ' (y := t) (by simpa [Real.dist_eq,abs_of_pos ht] using hl)
    linarith only [hK t ht,h,he]
  exact ⟨t,ht,by linarith only [he',mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hc.le)]⟩

end
end Astra.Multifractal
