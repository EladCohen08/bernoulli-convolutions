import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiParity

/-! # Exact sums at the golden ratio have a uniform normalized spacing -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (val Word)
open Density (dig)
variable {n : ℕ}

open Polynomial

lemma norm_bound (P : ℤ[X]) (h : aeval φ P ≠ 0) : 1 ≤ |aeval φ P| * |aeval ψ P| := by
  have h' : aeval ψ P ≠ 0 := mt (conjugate_zero P).mpr h
  let z := aeval φ P * aeval ψ P
  obtain ⟨a,c,h1,h2⟩ := pair_coordinates P
  let m := a^2+a*c-c^2
  have hm : z = (m:ℝ) := by
    unfold z m
    rw [h1,h2]
    push_cast
    linear_combination (a:ℝ)*c*goldenRatio_add_goldenConj + (c:ℝ)^2*goldenRatio_mul_goldenConj
  have hn : m ≠ 0 := by exact_mod_cast (show (m:ℝ) ≠ 0 by rw [← hm];exact mul_ne_zero h h')
  rw [← abs_mul,show aeval φ P * aeval ψ P = (m:ℝ) from hm,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

lemma reversed (u : Word Bool n) :
    ∃ P : ℤ[X], aeval φ P = φ^n*val fair n φ⁻¹ u ∧ |aeval ψ P| ≤ 4 := by
  induction n with
  | zero => exact ⟨0,by simp [Many.val],by norm_num⟩
  | succ n ih =>
    let v : Word Bool n := fun i => u i.castSucc
    let d := u (Fin.last n)
    obtain ⟨P,h1,h2⟩ := ih v
    let V : ℤ[X] := if d then 1 else 0
    have he (t : ℝ) : aeval t V = dig d := by cases hd : d <;> simp [V,hd,dig]
    have hv : val fair (n+1) φ⁻¹ u = val fair n φ⁻¹ v + φ⁻¹^n*dig d := by
      rw [Many.val,Fin.sum_univ_castSucc]
      rfl
    refine ⟨(P+V)*X,?_,?_⟩
    · rw [map_mul,map_add,aeval_X,h1,he,hv,pow_succ,inv_pow]
      have hp := goldenRatio_pos
      field_simp
    rw [map_mul,map_add,aeval_X,he,abs_mul]
    have h3 : |aeval ψ P + dig d| ≤ 5 := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (Density.dig_nonneg d)]
      linarith [Density.dig_le_one d]
    refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans ?_
    rw [abs_of_neg goldenConj_neg]
    nlinarith [goldenConj_sq,sq_nonneg (ψ+4/5)]

lemma gap : Spacing.Gap fair φ (1/8) := by
  intro n u v h
  obtain ⟨P,h1,h2⟩ := reversed u
  obtain ⟨Q,h3,h4⟩ := reversed v
  by_contra! hn
  have he : aeval φ (P-Q) ≠ 0 := by
    rw [map_sub,h1,h3,← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ goldenRatio_ne_zero) (sub_ne_zero.mpr hn)
  have ht : |aeval ψ (P-Q)| ≤ 8 := by
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith)
  have hs := (norm_bound _ he).trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  rw [map_sub,h1,h3,← mul_sub,abs_mul,abs_of_pos (pow_pos goldenRatio_pos _)] at hs
  linarith only [h,hs]

end
end Astra.Fibres.TestCase
