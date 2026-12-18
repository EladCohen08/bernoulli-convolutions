import Renyi.FiPartition

/-! # A one-dimensional optimization for constrained prefix growth -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {P : ℝ → ℝ} {q χ a b c L t g : ℝ}

/-- The fractional-moment upper bound, optimized over positive powers at most one. -/
def optimum (P : ℝ → ℝ) (χ q : ℝ) :=
  ⨅ t : Set.Ioc (0:ℝ) 1, (P (q*t) - χ) / (t:ℝ)

lemma line_lower (hq : 0 ≤ q) (hb : χ ≤ b)
    (hh : ∀ t, 0 < t → b ≤ P t + t*a) (h0 : b ≤ P 0) :
    b-χ-q*a ≤ optimum P χ q := by
  have : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  refine le_ciInf fun t => (le_div_iff₀ t.prop.1).mpr ?_
  have ht := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr t.prop.2)
  rcases hq.eq_or_lt with rfl|hq
  · simp only [zero_mul];linarith only [ht,h0]
  linarith only [ht,hh _ (mul_pos hq t.prop.1)]

lemma supporting_line (hc : ConvexOn ℝ (Set.Ici 0) P) (hq : 0 < q) :
    ∃ a, ∀ s, 0 ≤ s → P q + q*a ≤ P s + s*a := by
  let f := fun r : Set.Ioi q => (P q - P r)/((r:ℝ)-q)
  have : Nonempty (Set.Ioi q) := ⟨⟨q+1,by simp⟩⟩
  have hb (s : ℝ) (hs : 0 ≤ s) (hs' : s < q) (r : Set.Ioi q) :
      f r ≤ (P s-P q)/(q-s) := by
    have h : (P q-P s)/(q-s) ≤ (P r-P q)/((r:ℝ)-q) :=
      hc.slope_mono_adjacent hs (hq.trans r.prop).le hs' r.prop
    unfold f
    rw [← neg_sub (P r) (P q),neg_div,← neg_sub (P q) (P s),neg_div]
    exact neg_le_neg h
  have hf : BddAbove (Set.range f) := ⟨_,Set.forall_mem_range.mpr (hb 0 le_rfl hq)⟩
  refine ⟨⨆ r, f r,fun s hs => ?_⟩
  rcases lt_trichotomy s q with h|rfl|h
  · have h' := (le_div_iff₀ (sub_pos.mpr h)).mp (ciSup_le (hb s hs h))
    linarith only [h']
  · exact le_rfl
  have h' := (div_le_iff₀ (sub_pos.mpr h)).mp (le_ciSup hf (⟨s,h⟩ : Set.Ioi q))
  linarith only [h']

lemma optimum_bound (hχ : χ ≤ P 0) (hL : ∀ s, 0 ≤ s → P 0 - s*L ≤ P s)
    (hq : 0 ≤ q) (ht : 0 < t) (ht' : t ≤ 1) :
    χ + t * optimum P χ q ≤ P (q*t) := by
  have hb : BddBelow (Set.range (fun t : Set.Ioc (0:ℝ) 1 => (P (q*t) - χ)/(t:ℝ))) := by
    refine ⟨-(q*L),?_⟩
    rintro _ ⟨s,rfl⟩
    exact (le_div_iff₀ s.prop.1).mpr (by
      linarith only [hL _ (mul_nonneg hq s.prop.1.le),hχ])
  have h := (le_div_iff₀ ht).mp (ciInf_le hb (⟨t,ht,ht'⟩ : Set.Ioc (0:ℝ) 1))
  change optimum P χ q * t ≤ _ at h
  linarith only [h]

end
end Astra.Fibres
