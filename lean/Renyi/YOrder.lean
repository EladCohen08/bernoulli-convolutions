import Renyi.YAffine

/-! # Every finite density exponent is improvable for signed contractions -/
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

open Many (law)
open Renyi (HasDensityIn)
variable {q : ℝ}

lemma improve (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (hq : 1 ≤ q) (hf : HasDensityIn (law A l) q) :
    ∃ r : ℝ, q < r ∧ HasDensityIn (law A l) r := by
  obtain ⟨B⟩ := grouping A l (by decide : 0 < 2)
  have hp := sq_pos_of_ne_zero hl
  have hu' : l^2 < 1 := by rw [← sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  rw [grouped_law B (by decide) hu hp,Oriented.affine_iff B.pos _ (by linarith)] at hf
  obtain ⟨r,hr,h⟩ := Renyi.improve B.A hp hu' hq hf
  refine ⟨r,hr,?_⟩
  rw [grouped_law B (by decide) hu hp]
  exact affine_mem B.pos _ (by linarith) h

variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

theorem strict_order (A : Alphabet α) (hq : 1 < q)
    (hf : HasDensityIn (law A l) q) : log β < Renyi.h A l q := by
  obtain ⟨B⟩ := grouping A l (by decide : 0 < 2)
  have h2 : 1 < β^2 := one_lt_pow₀ hb (by decide)
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  rw [grouped_law B (by decide) hu (by rw [pair_l hl];positivity),
    Oriented.affine_iff B.pos _ (by linarith),pair_l hl] at hf
  have h := pair_strict B hl hb ha hp hs hf.1
  have hh := Renyi.strict_algebraic B.A (by positivity) (inv_lt_one_of_one_lt₀ h2) (ha.pow 2).inv
    hq (by rwa [inv_inv]) hf
  rw [inv_inv,log_pow,← pair_l hl,grouped_h B (by decide) hq,Nat.cast_ofNat] at hh
  linarith

end
end Astra.Oriented
