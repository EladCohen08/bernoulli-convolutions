import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiLambda

/-! # Two scaled remainders determine the first pair of digits -/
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

def ev (w : Word Bool n) := (l^4/2)*(val fair n l w + val fair n (-l) w)
def od (w : Word Bool n) := (l^4/2)*(val fair n l w - val fair n (-l) w)

lemma first_digit (t : ℝ) (w : Word Bool (n+1)) :
    val fair (n+1) t w = dig (w 0) + t*val fair n t (fun i => w i.succ) := by
  unfold Many.val Many.term
  rw [Fin.sum_univ_succ,mul_sum]
  simp [fair,Renyi.binary,pow_succ',mul_assoc]

lemma tail_bounds (w : Word Bool n) :
    (0 ≤ ev w ∧ ev w < 1) ∧ (0 ≤ od w ∧ od w < l) := by
  have h := lpos
  induction n with
  | zero => simp [ev,od,Many.val,h]
  | succ n ih =>
    let v : Word Bool n := fun i => w i.succ
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := ih v
    have he : ev w = l^4*dig (w 0)+l*od v := by
      rw [ev,first_digit,first_digit,od]
      unfold v
      ring
    have ho : od w = l*ev v := by
      rw [od,first_digit,first_digit,ev]
      unfold v
      ring
    rw [he,ho]
    have hu := mul_le_mul_of_nonneg_left (Density.dig_le_one (w 0))
      (by positivity : 0 ≤ l^4)
    refine ⟨⟨add_nonneg (mul_nonneg (by positivity) (Density.dig_nonneg _)) (mul_nonneg h.le hc),
      ?_⟩,mul_nonneg h.le ha,mul_lt_of_lt_one_right h hb⟩
    linarith only [l_four,hu,mul_lt_mul_of_pos_left hd h]

lemma two (t : ℝ) (w : Word Bool 2) :
    val fair 2 t w = dig (w 0) + t*dig (w 1) := by
  simp [Many.val,Many.term,fair,Renyi.binary,Fin.sum_univ_succ]

lemma unique_bit {a b c : ℝ} {i j : Bool} (ha : 0 ≤ a ∧ a < c)
    (hb : 0 ≤ b ∧ b < c) (he : c * dig i + a = c * dig j + b) : i = j := by
  cases i <;> cases j <;> first | rfl | simp [dig] at he; linarith

end
end Astra.Fibres.TestCase
