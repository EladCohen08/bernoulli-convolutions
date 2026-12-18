import Astra.Posterior

/-! # Extracting fair bits from a finite distribution

A maximal fractional matching suffices. Greedily remove equal masses
at two compatible points until no compatible pair remains. Each removal
eliminates at least one point. This avoids choosing continuous quantiles.
-/
open Finset Real
namespace Astra.Information
noncomputable section
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Finite, unnormalized mixtures of fair choices along allowed edges. -/
inductive Paired (R : Ω → Ω → Prop) : (Ω → ℝ) → Prop
  | zero : Paired R 0
  | add {w : Ω → ℝ} (h : Paired R w) (x y : Ω) (hxy : R x y) (a : ℝ) (ha : 0 < a) :
      Paired R (fun z => w z + (if z = x then a else 0) + (if z = y then a else 0))

theorem maximal_pairing (R : Ω → Ω → Prop) (hir : ∀ x, ¬ R x x)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ r : Ω → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ w x) ∧ Paired R (w - r) ∧
      ∀ x y, 0 < r x → 0 < r y → ¬ R x y := by
  by_cases h : ∃ x y, 0 < w x ∧ 0 < w y ∧ R x y
  · obtain ⟨x,y,hx,hy,hxy⟩ := h
    have hn : x ≠ y := by rintro rfl; exact hir x hxy
    let a := min (w x) (w y)
    have ha : 0 < a := lt_min hx hy
    let v := fun z => w z - (if z = x then a else 0) - (if z = y then a else 0)
    have hv (z) : 0 ≤ v z ∧ v z ≤ w z := by
      by_cases ex : z = x
      · subst z; simp [v, hn, a]; constructor <;> grind
      by_cases ey : z = y
      · subst z; simp [v, ex, a]; constructor <;> grind
      simp [v, ex, ey, hw]
    have hlt : (univ.filter fun z => 0 < v z).card < (univ.filter fun z => 0 < w z).card := by
      apply card_lt_card
      refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hz).2
        (hv z).2⟩, ?_⟩
      intro he
      rcases le_total (w x) (w y) with e | e
      · have := (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ x, hx⟩))).2
        simp [v, hn, a, e] at this
      · have := (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ y, hy⟩))).2
        simp [v, Ne.symm hn, a, e] at this
    obtain ⟨r,hr,hm,hs⟩ := maximal_pairing R hir v (fun z => (hv z).1)
    refine ⟨r, fun z => ⟨(hr z).1, (hr z).2.trans (hv z).2⟩, ?_, hs⟩
    convert hm.add x y hxy a ha using 1
    ext z
    simp only [Pi.sub_apply, v]
    ring
  push Not at h
  exact ⟨w, fun z => ⟨hw z,le_rfl⟩, by rw [sub_self]; exact .zero, h⟩
termination_by (univ.filter fun z => 0 < w z).card
decreasing_by exact hlt

end
end Astra.Information
#print axioms Astra.Information.maximal_pairing
