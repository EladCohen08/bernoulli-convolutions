import Renyi.YPair

/-! # Strict necessity and the exact square test for both signs -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}
variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

open Many (law rate rate_surplus)
open Renyi (HasDensityIn)
variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hi : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hi hs

lemma pair_strict (hac : law C.A ((β^2)⁻¹) ≪ volume) :
    log (β^2) < rate C.A ((β^2)⁻¹) := by
  have hb' : 1 < β^2 := one_lt_pow₀ hb (by decide)
  let f := fun x => ((law C.A ((β^2)⁻¹)).rnDeriv volume x).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have h1 : ∫ x, f x = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  obtain ⟨δ,hd,hδ⟩ := Spacing.common_mass C.A hb' hf (fun _ => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv (by rw [h1];exact zero_lt_one)
  obtain ⟨m,hm,u,v,huv,he⟩ := close_pair C hl hb ha hi hs hd hac
  have hh := (hδ m u v huv).trans_le (rate_surplus C.A (by positivity)
    (inv_lt_one_of_one_lt₀ hb') hac hm u v he)
  rw [inv_inv] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (Nat.cast_nonneg m))

variable (A) in
theorem strict (hac : law A l ≪ volume) : log β < rate A l := by
  obtain ⟨B⟩ := grouping A l (by decide : 0 < 2)
  rw [grouped_law B (by decide) (by rw [hl];exact inv_lt_one_of_one_lt₀ hb)
    (by rw [pair_l hl];positivity), Many.affine_iff B.pos,pair_l hl] at hac
  have hh := pair_strict B hl hb ha hi hs hac
  rw [log_pow,← pair_l hl,Low.grouped_rate B (by decide),Nat.cast_ofNat] at hh
  linarith only [hh]

variable (A) in
theorem square : HasDensityIn (law A l) 2 ↔ log β < Renyi.h A l 2 := by
  rw [← collision_rate_abs,hl,← Spacing.square A hb ha hi hs]
  rcases le_total 0 l with h|h
  · rw [abs_of_nonneg h] at hl
    rw [hl]
  rw [abs_of_nonpos h] at hl
  rw [show l = -(β⁻¹) by linarith only [hl]]
  exact signed_square_iff A (by positivity) (inv_lt_one_of_one_lt₀ hb)

end
end Astra.Oriented
#print axioms Astra.Oriented.strict
#print axioms Astra.Oriented.square
