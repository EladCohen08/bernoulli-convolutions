import Renyi.OGroupEntropy
import Renyi.OProduct
import Renyi.FRate

/-! # Signed real and purely imaginary parameters at all finite orders -/
open MeasureTheory Filter Topology Real
open Complex (I)
namespace Astra.Orders
open Many (Alphabet law)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l q ρ : ℝ}

lemma affine_dimension {μ : Measure ℝ} [IsProbabilityMeasure μ] {d b : ℝ} (c : ℝ)
    (hb : 0 < b) (hq : 1 < q) (hd : HasLqDimension μ q d) :
    HasLqDimension (μ.map (fun x => c+b*x)) q d := by
  have h (x y : ℝ) : dist (c+b*x) (c+b*y) = b * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hb]
  exact hd.biLipschitz hq (by fun_prop) (inv_pos.mpr hb) hb
    (fun x y => by rw [h,inv_mul_cancel_left₀ hb.ne']) (fun x y => (h x y).le)

/-- All positive real contractions, arbitrary real digits in the normalized
alphabet, arbitrary positive probabilities. No separation is required. -/
theorem positive_dimension {β : ℝ} (hb : 1 < β) (hq : 1 < q) :
    HasLqDimension (law A β⁻¹) q (min 1 (Renyi.h A β⁻¹ q / log β)) :=
  dimension_of_rate A hb hq (Free.exact_rate A hb hq)

/-- The exact entropy of the *signed* finite expansion is used here. -/
theorem signed_dimension (hl : l ≠ 0) (hu : |l| < 1)
    (hq : 1 < q) :
    HasLqDimension (law A l) q (min 1 (Renyi.h A l q / log |l|⁻¹)) := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have hp := sq_pos_of_ne_zero hl
  have hb : 1 < (l^2)⁻¹ := (one_lt_inv₀ hp).mpr (by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
  have hd := positive_dimension C.A hb hq
  rw [inv_inv,grouped_h C (by decide) hq,Nat.cast_ofNat,← sq_abs l,← inv_pow,log_pow,
    Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  rw [sq_abs] at hd
  rw [grouped_law C (by decide) hu hp]
  exact affine_dimension _ C.pos hq hd

/-- True Euclidean balls in the plane. The factor of two comes from independence,
and the entropy is computed on the real even subsequence with ratio −ρ². -/
theorem imaginary_dimension (h : ρ ≠ 0) (hu : ρ^2 < 1)
    (hq : 1 < q) :
    HasLqDimension (Planar.law A (ρ*I)) q
      (2 * min 1 (Renyi.h A (-(ρ^2)) q / log (ρ^2)⁻¹)) := by
  have hp := sq_pos_of_ne_zero h
  have hd := signed_dimension A (neg_ne_zero.mpr hp.ne')
    (by rw [abs_neg,abs_of_pos hp]; exact hu) hq
  rw [abs_neg,abs_of_pos hp] at hd
  rw [Planar.imaginary_law A hu,two_mul]
  exact (hd.prod hq hd).biLipschitz hq (by unfold Planar.plane; fun_prop) (by positivity)
    (by positivity) (Planar.plane_inv_lip h) (Planar.plane_lip ρ)

end
end Astra.Orders
#print axioms Astra.Orders.positive_dimension
#print axioms Astra.Orders.signed_dimension
#print axioms Astra.Orders.imaginary_dimension
