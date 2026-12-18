import Many.Statements
import Renyi.GFine

/-! # Absolute continuity for real digit positions -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open MeasureTheory Many
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {β : ℝ}

theorem criterion (A : Alphabet α) (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    law A β⁻¹ ≪ volume ↔ log β < rate A β⁻¹ := by
  refine ⟨Many.strict A hb hu ha hp hs,fun hg => ?_⟩
  obtain ⟨H,hh,hf⟩ := fine A hb ha hp hs hg
  obtain ⟨F,hF⟩ := base_exists hb ha hp hs
  have hl : 1/2 < β⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) (zero_lt_one.trans hb)]
    exact hu
  exact density_of_fine A hl (inv_lt_one_of_one_lt₀ hb) hf
    (by simpa only [one_div,inv_inv] using hh) (biased_decay A hF)

/-- The probabilities are positive. Positions may coincide and need not be algebraic.
The exact entropy groups all coincidences among finite prefix sums. -/
theorem classification (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)
    (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    (distribution μ d β⁻¹ ≪ volume ↔ log β < entropyRate μ d β⁻¹) ∧
    (Measure.MutuallySingular (distribution μ d β⁻¹) volume ↔ entropyRate μ d β⁻¹ ≤ log β) := by
  obtain ⟨C⟩ := normalize μ d hw hne
  have hiff : distribution μ d β⁻¹ ≪ volume ↔ log β < entropyRate μ d β⁻¹ := by
    rw [C.law_eq (by positivity) (inv_lt_one_of_one_lt₀ hb),affine_iff C.pos,C.rate_eq]
    exact criterion C.A hb hu ha hp hs
  refine ⟨hiff,?_,real_singular μ d hw hne hb hu ha hp hs⟩
  rintro ⟨S,hm,h0,hc⟩
  by_contra! hgt
  have h1 := hiff.mpr hgt hc
  rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
  exact one_ne_zero h1

end
end Astra.Resolution
#print axioms Astra.Resolution.classification
