import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiTailBits

/-! # Recovering half the letters at a point of high multiplicity -/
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

def join (x m : Word Bool 2) (w : Word Bool n) := Fin.append x (Fin.append m w)

lemma join_value (t : ℝ) (x m : Word Bool 2) (w : Word Bool n) :
    val fair (2+(2+n)) t (join x m w) =
      dig (x 0) + t*dig (x 1) + t^2*val fair 2 t m + t^4*val fair n t w := by
  rw [join,Many.append_value,Many.append_value,two t x]
  ring

lemma recover {x y m : Word Bool 2} {u v : Word Bool n}
    (h : val fair (2+(2+n)) l (join x m u) = val fair (2+(2+n)) l (join y m v)) :
    x = y ∧ val fair n l u = val fair n l v := by
  have h' := reflect_eq h
  rw [join_value,join_value] at h h'
  have h0 : x 0 = y 0 := by
    apply unique_bit (tail_bounds u).1 (tail_bounds v).1
    unfold ev
    linear_combination h/2 + h'/2
  have h1 : x 1 = y 1 := by
    apply unique_bit (tail_bounds u).2 (tail_bounds v).2
    unfold od
    linear_combination h/2 - h'/2
  have he : x = y := by funext i; fin_cases i <;> assumption
  subst y
  have hpos := lpos
  exact ⟨rfl,mul_left_cancel₀ (show l^4 ≠ 0 by positivity) (add_left_cancel h)⟩

def solutions (n : ℕ) (a : ℝ) : ℝ :=
  ∑ w : Word Bool n, if val fair n l w = a then (1:ℝ) else 0

lemma middle (m : Word Bool 2) (a : ℝ) {B : ℝ} (hp : 0 ≤ B)
    (h : ∀ t, solutions n t ≤ B) :
    ∑ x : Word Bool 2, ∑ w : Word Bool n,
      (if val fair (2+(2+n)) l (join x m w) = a then (1:ℝ) else 0) ≤ B := by
  by_cases hs : ∃ x, ∃ w : Word Bool n, val fair (2+(2+n)) l (join x m w) = a
  · obtain ⟨x,u,he⟩ := hs
    rw [sum_eq_single x]
    · refine le_trans (b := solutions n (val fair n l u)) ?_ (h _)
      unfold solutions
      refine sum_le_sum fun w _ => ?_
      split
      · rename_i hw
        rw [ite_eq_left (recover (hw.trans he.symm)).2]
      split <;> norm_num
    · intro y _ hy
      exact sum_eq_zero fun w _ => ite_eq_right fun hw => hy (recover (hw.trans he.symm)).1
    simp
  push Not at hs
  simpa [hs] using hp

end
end Astra.Fibres.TestCase
