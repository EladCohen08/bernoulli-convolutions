import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiRoot

/-! # The overlap 10000 = 00101 and the reflected evaluation -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (val Word)
open Density (NoOverlap dig)
open Polynomial

abbrev l : ℝ := b⁻¹

lemma lpos : 0 < l := inv_pos.mpr b_pos
lemma llt : l < 1 := inv_lt_one_of_one_lt₀ b_gt
lemma l_sq : l^2 = φ⁻¹ := by rw [l,inv_pow,b_sq]
lemma l_four : l^4 + l^2 = 1 := by
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,l_sq,inv_goldenRatio,neg_sq,goldenConj_sq]
  ring

lemma l_poly : b^3 - b = l := by
  have h4 : b^4 = b^2+1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,b_sq,goldenRatio_sq]
  rw [l,← mul_left_inj' b_pos.ne',inv_mul_cancel₀ b_pos.ne']
  linarith only [h4]

lemma collision : ¬ NoOverlap l := by
  intro h
  let u : Word Bool 5 := fun i => decide (i.val = 0)
  let v : Word Bool 5 := fun i => decide (i.val = 2 ∨ i.val = 4)
  have he : val fair 5 l u = val fair 5 l v := by
    simp [Many.val,Many.term,fair,Renyi.binary,dig,u,v,Fin.sum_univ_succ]
    simpa [l,add_comm] using l_four.symm
  have hi : Function.Injective (val fair 5 l) := Overlap.value_injective h 5
  have hh := congrFun (hi he) 0
  simp [u,v] at hh

def encode {n : ℕ} (u : Word Bool n) : ℤ[X] :=
  ∑ i : Fin n, (X^3-X)^(i:ℕ) * (if u i then 1 else 0)

lemma encoded {n : ℕ} (u : Word Bool n) (t : ℝ) :
    aeval t (encode u) = val fair n (t^3-t) u := by
  simp only [encode,map_sum,Many.val,Many.term,map_mul,map_pow,map_sub,aeval_X,
    apply_ite (aeval t),map_one,map_zero]
  rfl

lemma reflect_eq {n : ℕ} {u v : Word Bool n} (h : val fair n l u = val fair n l v) :
    val fair n (-l) u = val fair n (-l) v := by
  have he : aeval b (encode u - encode v) = 0 := by
    rw [map_sub,encoded,encoded,l_poly,h,sub_self]
  have hh := flip_zero he
  rw [map_sub,encoded,encoded,show (-b)^3- -b = -l by linarith only [l_poly],sub_eq_zero] at hh
  exact hh

end
end Astra.Fibres.TestCase
