import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiGolden

/-! # Conjugation across the square root of the golden ratio -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Polynomial

lemma even_odd (P : ℤ[X]) :
    ∃ Q R : ℤ[X], aeval b P = aeval φ Q + b * aeval φ R ∧
      aeval (-b) P = aeval φ Q - b * aeval φ R := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨C a,0,by simp,by simp⟩
  | add _ _ h k =>
    obtain ⟨U,V,h1,h2⟩ := h
    obtain ⟨Q,R,h3,h4⟩ := k
    exact ⟨U+Q,V+R,by rw [map_add,h1,h3,map_add,map_add];ring,
      by rw [map_add,h2,h4,map_add,map_add];ring⟩
  | monomial n a ih =>
    obtain ⟨Q,R,h1,h2⟩ := ih
    refine ⟨X*R,Q,?_,?_⟩
    · rw [pow_succ,← mul_assoc,map_mul,h1,aeval_X,map_mul,aeval_X]
      linear_combination aeval φ R * b_sq
    rw [pow_succ,← mul_assoc,map_mul,h2,aeval_X,map_mul,aeval_X]
    linear_combination aeval φ R * b_sq

lemma flip_zero {P : ℤ[X]} (h : aeval b P = 0) : aeval (-b) P = 0 := by
  obtain ⟨Q,R,h1,h2⟩ := even_odd P
  have he : aeval φ Q = -(b * aeval φ R) := eq_neg_of_add_eq_zero_left (h1.symm.trans h)
  have hs : aeval φ (Q^2 - X*R^2) = 0 := by
    rw [map_sub,map_mul,map_pow,map_pow,aeval_X,he,neg_sq,mul_pow,b_sq,sub_self]
  rw [conjugate_zero,map_sub,map_mul,map_pow,map_pow,aeval_X] at hs
  have hz : aeval ψ R = 0 := by
    by_contra! hn
    linarith only [hs,sq_nonneg (aeval ψ Q),mul_neg_of_neg_of_pos goldenConj_neg
      (sq_pos_of_ne_zero hn)]
  rw [← conjugate_zero] at hz
  rw [h2,he,hz]
  ring

lemma flip_root {P : ℤ[X]} (h : (b:ℂ) ∈ P.aroots ℂ) : ((-b : ℝ):ℂ) ∈ P.aroots ℂ := by
  obtain ⟨hn,hz⟩ := mem_aroots.mp h
  refine mem_aroots.mpr ⟨hn,?_⟩
  change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) b) P = 0 at hz
  change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) (-b)) P = 0
  rw [aeval_algHom_apply] at hz ⊢
  have he := (map_eq_zero_iff _ (IsScalarTower.toAlgHom ℤ ℝ ℂ).injective).mp hz
  rw [flip_zero he,map_zero]

theorem nonexceptional : (¬ IsPisot b) ∧ (¬ IsSalem b) := by
  have hn : ((-b:ℝ):ℂ) ≠ b := fun h => by linarith [Complex.ofReal_injective h,b_pos]
  have ht : 1 < ‖((-b:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,norm_neg,Real.norm_of_nonneg b_pos.le]
    exact b_gt
  constructor
  · rintro ⟨_,_,_,hz,H⟩
    exact ht.not_ge (H.2 _ (flip_root hz) hn).le
  rintro ⟨_,_,_,hz,H⟩
  exact ht.not_ge (H.2.1 _ (flip_root hz) hn)

end
end Astra.Fibres.TestCase
