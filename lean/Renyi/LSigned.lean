import Renyi.LProduct
import Renyi.LBlock

/-! # All real signs and the imaginary axis for orders below one -/
open Real MeasureTheory Filter Topology
open Complex (I)
namespace Astra.Low
open Orders
open Many (Alphabet law)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l q ρ : ℝ}

lemma affine_dimension {μ : Measure ℝ} [IsProbabilityMeasure μ] {d b : ℝ} (c : ℝ)
    (hb : 0 < b) (h : Thick μ) (hq : q ≤ 1) (hd : HasLqDimension μ q d) :
    HasLqDimension (μ.map (fun x => c+b*x)) q d := by
  have he (x y : ℝ) : dist (c+b*x) (c+b*y) = b * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hb]
  exact h.biLipschitz hq hd (by fun_prop) (inv_pos.mpr hb) hb
    (fun x y => by rw [he,inv_mul_cancel_left₀ hb.ne']) (fun x y => (he x y).le)

theorem signed_dimension (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q) (he : q < 1) :
    HasLqDimension (law A l) q (lowDim A l q) := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have hp := sq_pos_of_ne_zero hl
  have hu' := pow_lt_one₀ (abs_nonneg _) hu (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs] at hu'
  have hb : 1 < (l^2)⁻¹ := (one_lt_inv₀ hp).mpr hu'
  have hd := positive_dimension C.A hb hq he
  rw [← envelope_inv C.A hb,inv_inv] at hd
  rw [grouped_law C (by decide) hu hp,← grouped_dim C hl hu (by decide) hq he.le]
  apply affine_dimension _ C.pos (thick_law C.A hp.ne' (by rwa [abs_of_pos hp])) he.le
  rw [lowDim,abs_of_pos hp]
  exact hd

lemma imaginary_thick (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    Thick (Planar.law A (ρ*I)) := by
  have hp := sq_pos_of_ne_zero h
  have ht := thick_law A (neg_ne_zero.mpr hp.ne') (by rw [abs_neg,abs_of_pos hp]; exact hu)
  rw [Planar.imaginary_law A hu]
  exact (ht.prod ht).map (by unfold Planar.plane; fun_prop) (Planar.plane_lip ρ) (by positivity)

theorem imaginary_dimension (h : ρ ≠ 0) (hu : ρ^2 < 1) (hq : 0 ≤ q) (he : q < 1) :
    HasLqDimension (Planar.law A (ρ*I)) q (2 * lowDim A (-(ρ^2)) q) := by
  have hp := sq_pos_of_ne_zero h
  have hl := neg_ne_zero.mpr hp.ne'
  have hu' : |-(ρ^2)| < 1 := by rwa [abs_neg,abs_of_pos hp]
  have ht := thick_law A hl hu'
  have hd := signed_dimension A hl hu' hq he
  rw [Planar.imaginary_law A hu,two_mul]
  exact (ht.prod ht).biLipschitz he.le (ht.dimension_prod ht he.le hd hd)
    (by unfold Planar.plane; fun_prop) (by positivity) (by positivity)
    (Planar.plane_inv_lip h) (Planar.plane_lip ρ)

end
end Astra.Low
#print axioms Astra.Low.signed_dimension
#print axioms Astra.Low.imaginary_dimension
