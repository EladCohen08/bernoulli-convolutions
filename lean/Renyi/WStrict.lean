import Renyi.WMeet
import Renyi.GAll

/-! # The strict entropy criterion on the full range of expanding bases -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open MeasureTheory Many
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {β : ℝ}

lemma threshold (A : Alphabet α) (hb : 1 < β) (hac : law A β⁻¹ ≪ volume) :
    log β ≤ rate A β⁻¹ := by
  have hl : 0 < β⁻¹ := by positivity
  obtain ⟨m,hm,u,v,he⟩ := apart_exists A hb
  have h := rate_surplus A hl (inv_lt_one_of_one_lt₀ hb) hac hm u v he
  have hp (x : ℝ) : 0 ≤ ((law A β⁻¹).rnDeriv volume x).toReal := ENNReal.toReal_nonneg
  have hn := branch_nonneg (m := m) A hl hp
  have hh := (integral_nonneg (fun x => le_min (hn u x) (hn v x))).trans h
  rw [inv_inv] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem strict (A : Alphabet α) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hi : ¬ IsPisot β) (hs : ¬ IsSalem β) (hac : law A β⁻¹ ≪ volume) :
    log β < rate A β⁻¹ := by
  obtain ⟨F,hF⟩ := base_exists hb ha hi hs
  have hg : ∀ ρ, 0 < ρ → ¬Gap A β ρ := fun _ hr h =>
    (threshold A hb hac).not_gt (entropy_drop h hr hF)
  let f := fun x => ((law A β⁻¹).rnDeriv volume x).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have h1 : ∫ x, f x = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  obtain ⟨δ,hd,hδ⟩ := Spacing.common_mass A hb hf (fun _ => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv (by rw [h1];exact zero_lt_one)
  obtain ⟨m,hm,u,v,huv,he⟩ := close_apart hg hb ha hi hs hd
  have hh := (hδ m u v huv).trans_le (rate_surplus A (by positivity)
    (inv_lt_one_of_one_lt₀ hb) hac hm u v he)
  rw [inv_inv] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (Nat.cast_nonneg m))

theorem criterion (A : Alphabet α) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    law A β⁻¹ ≪ volume ↔ log β < rate A β⁻¹ :=
  ⟨Spacing.strict A hb ha hp hs, Resolution.density A hb ha hp hs⟩

/-- The probabilities are positive. Positions may coincide and need not be algebraic.
The exact entropy groups all coincidences among finite prefix sums. -/
theorem classification (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)
    (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    (distribution μ d β⁻¹ ≪ volume ↔ log β < entropyRate μ d β⁻¹) ∧
    (Measure.MutuallySingular (distribution μ d β⁻¹) volume ↔ entropyRate μ d β⁻¹ ≤ log β) := by
  obtain ⟨C⟩ := normalize μ d hw hne
  have hiff : distribution μ d β⁻¹ ≪ volume ↔ log β < entropyRate μ d β⁻¹ := by
    rw [C.law_eq (by positivity) (inv_lt_one_of_one_lt₀ hb),affine_iff C.pos,C.rate_eq]
    exact Spacing.criterion C.A hb ha hp hs
  refine ⟨hiff,?_,fun h => pure μ d hw hne (by positivity) (inv_lt_one_of_one_lt₀ hb)
    (fun hac => h.not_gt (hiff.mp hac))⟩
  rintro ⟨S,hm,h0,hc⟩
  by_contra! hgt
  have h1 := hiff.mpr hgt hc
  rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
  exact one_ne_zero h1

end
end Astra.Spacing
#print axioms Astra.Spacing.strict
#print axioms Astra.Spacing.classification
