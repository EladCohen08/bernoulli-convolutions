import Renyi.Multifractal

/-! # At most one positive order can fail the multifractal formalism -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

/-- Failure means a supporting line whose intercept is not the dimension
of the corresponding level set. -/
def exceptionalOrder (l q : ℝ) : Prop :=
  0 < q ∧ ∃ a b, Supports (pressure p d l) q a b ∧
    dimH (level (distribution p d l) a) ≠ ENNReal.ofReal b

theorem exceptional_order_le (hl : l ≠ 0) (hu : |l| < 1) {t : ℝ}
    (hq : exceptionalOrder p d l q) (ht : exceptionalOrder p d l t) : t ≤ q := by
  obtain ⟨hq,a,b,hs,hbad⟩ := hq
  obtain ⟨ht,c,e,hs',hbad'⟩ := ht
  have h := (level_or_corner p d hl hu hq hs).resolve_left hbad
  have h' := (level_or_corner p d hl hu ht hs').resolve_left hbad'
  obtain ⟨_,_,_,ha,hb,_⟩ := h
  obtain ⟨_,_,_,_,he,_⟩ := h'
  have hx := hs.2 t ht
  have hy := hs'.1
  by_contra! hlt
  linarith only [hx,hy,hb,he,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ha)]

theorem at_most_one_exception (hl : l ≠ 0) (hu : |l| < 1) :
    Set.Subsingleton {t | exceptionalOrder p d l t} :=
  fun _ hx _ hy => le_antisymm (exceptional_order_le p d hl hu hy hx)
    (exceptional_order_le p d hl hu hx hy)

end
end Astra.RandomSeries
