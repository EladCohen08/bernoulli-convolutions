import Astra.Pisot
import Astra.Dyadic
import Astra.Law

/-!
# Sahlsten, Problem 2.7

Use the primitive irreducible integer polynomial with positive leading
coefficient throughout. Frequencies t correspond to the character exp(iπtx).
The only input left in the reduction is an upper bound in the strict
Mahler-gap case. No nondecay or measure-theoretic assumption is needed.
-/

open Polynomial MeasureTheory Real Filter
open scoped Topology
namespace Astra

def FastDecay (a : ℝ) : Prop :=
  RapidLog (fun t => ‖charFun (signLaw a) (t * π)‖)

theorem fast_iff_product {a : ℝ} (ha : 1 < a) :
    FastDecay a ↔ RapidLog (amplitude a) := by
  unfold FastDecay
  simp_rw [char_norm ha]

/-- In particular the decay is little-o, at each fixed exponent. -/
theorem fast_limit {a A : ℝ} (hf : FastDecay a) (hA : 0 < A) :
    Tendsto (fun t : ℝ => (log |t|) ^ A * ‖charFun (signLaw a) (t * π)‖)
      (comap abs atTop) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hf (A + 1) (by positivity)
  have ht : Tendsto (fun t : ℝ => |t|) (comap abs atTop) atTop := tendsto_comap
  have hu := tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht.eventually_gt_atTop 1] with t ht'
    have := Real.log_pos ht'
    positivity
  · filter_upwards [ht.eventually_gt_atTop 1, ht.eventually_ge_atTop R] with t ht' hr
    have hl := Real.log_pos ht'
    refine (mul_le_mul_of_nonneg_left (hR t hr) (by positivity : 0 ≤ log |t| ^ A)).trans ?_
    rw [← Real.rpow_add hl, show A + -(A+1) = -1 by ring, Real.rpow_neg_one]
    exact le_rfl

theorem dyadic_fast : FastDecay 2 :=
  (fast_iff_product (by norm_num)).mpr rapid_dyadic

theorem pisot_obstruction {p : ℤ[X]} {a : ℝ} (ha : 1 < a)
    (hz : (a : ℂ) ∈ p.aroots ℂ) (hi : Inside p a) (hne : a ≠ 2) :
    ¬ FastDecay a := fun hf => pisot_not_rapid ha hz hi hne ((fast_iff_product ha).mp hf)

/-- Target of the algebraic-powers argument. This is a proposition, not a proof. -/
def GapEstimate : Prop :=
  ∀ (p : ℤ[X]) (a : ℝ), Irreducible p → 0 < p.leadingCoeff →
    1 < a → (a : ℂ) ∈ p.aroots ℂ →
    a < (p.map (Int.castRingHom ℂ)).mahlerMeasure → SlowBound (amplitude a)

/-- The intended classification for non-Salem algebraic reciprocals. -/
def NonSalemClassification : Prop :=
  ∀ (p : ℤ[X]) (a : ℝ), Irreducible p → 0 < p.leadingCoeff →
    1 < a → (a : ℂ) ∈ p.aroots ℂ → ¬ Boundary p a →
    (FastDecay a ↔ ¬ Inside p a ∨ a = 2)

theorem classification_of_gap_estimate (estimate : GapEstimate) : NonSalemClassification := by
  intro p a hir hp ha hz hb
  constructor
  · intro hf
    exact or_iff_not_imp_right.mpr fun h hi => pisot_obstruction ha hz hi h hf
  · rintro (hi | rfl)
    · exact (fast_iff_product ha).mpr <| rapid_of_slow <|
        estimate p a hir hp ha hz (mahler_gap ha hp hz hi hb)
    · exact dyadic_fast

end Astra
#print axioms Astra.fast_limit
#print axioms Astra.dyadic_fast
#print axioms Astra.pisot_obstruction
#print axioms Astra.classification_of_gap_estimate
