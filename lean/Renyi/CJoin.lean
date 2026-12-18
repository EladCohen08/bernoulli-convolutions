import Renyi.CEvenOdd

/-! # Subadditivity of exact entropy under addition of two independent series -/
open Real MeasureTheory Filter Finset
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet Word letters val prob prob_pos)
open Renyi (Z H h)
noncomputable section

variable {α γ δ : Type} [Fintype α] [Fintype γ] [Fintype δ]

/-- An affine image of two independent letters. The map to real positions may
identify arbitrarily many pairs, even when both coefficients are nonzero. -/
structure Join (A : Alphabet α) (B : Alphabet γ) (C : Alphabet δ)
    (a b : ℝ) where
  e : α × γ ≃ δ
  c : ℝ
  wt : ∀ x y, C.p (e (x,y)) = A.p x * B.p y
  d : ∀ x y, C.d (e (x,y)) = c + a*A.d x + b*B.d y

namespace Join
variable {A : Alphabet α} {B : Alphabet γ} {C : Alphabet δ} {a b : ℝ}
    (J : Join A B C a b)

def word (n : ℕ) : Word α n × Word γ n ≃ Word δ n where
  toFun x i := J.e (x.1 i,x.2 i)
  invFun z := (fun i => (J.e.symm (z i)).1,fun i => (J.e.symm (z i)).2)
  left_inv x := by simp
  right_inv z := by simp

lemma product {n : ℕ} (x : Word α n) (y : Word γ n) :
    (letters C n).wt (J.word n (x,y)) = (letters A n).wt x * (letters B n).wt y := by
  simp only [Tensor.Law.wt,letters,word,Equiv.coe_fn_mk,J.wt,prod_mul_distrib]

lemma position (l : ℝ) {n : ℕ} (x : Word α n) (y : Word γ n) :
    val C n l (J.word n (x,y)) = (∑ i : Fin n, l^i.val * J.c) +
      a * val A n l x + b * val B n l y := by
  simp only [Many.val,Many.term,word,Equiv.coe_fn_mk,J.d,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma fibre (l : ℝ) {n : ℕ} (x : Word α n) (y : Word γ n) :
    prob A l n x * prob B l n y ≤ prob C l n (J.word n (x,y)) := by
  unfold prob Information.mass
  rw [← (J.word n).sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [J.product,J.position]
  have hh := mul_nonneg (Many.positive A n u).le (Many.positive B n v).le
  split_ifs <;> simp_all only [mul_zero,zero_mul,le_refl]
  grind

lemma word_form (A : Alphabet α) (l q : ℝ) (n : ℕ) :
    Z A l q n = ∑ x, (letters A n).wt x * prob A l n x ^ (q-1) := by
  rw [← show (fun x => Renyi.weight A l n (val A n l x)) = prob A l n from rfl,
    ← Renyi.grouped A l n (fun z => Renyi.weight A l n z ^ (q-1))]
  refine sum_congr rfl fun z hz => ?_
  have he := Real.rpow_add (Renyi.weight_pos A l hz) 1 (q-1)
  rwa [Real.rpow_one,show (1:ℝ)+(q-1) = q by ring] at he

include J in
lemma entropy (l : ℝ) {q : ℝ} (hq : 1 < q) (n : ℕ) :
    H C l q n ≤ H A l q n + H B l q n := by
  have hz : Z A l q n * Z B l q n ≤ Z C l q n := by
    rw [word_form,word_form,word_form,← (J.word n).sum_comp,Fintype.sum_prod_type,sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [J.product,mul_mul_mul_comm,← Real.mul_rpow (prob_pos A ..).le (prob_pos B ..).le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg (prob_pos ..).le (prob_pos ..).le) (J.fibre l x y) (by linarith))
      (mul_nonneg (Many.positive ..).le (Many.positive ..).le)
  unfold H
  rw [← add_div,← neg_add,← log_mul (Renyi.z_pos ..).ne' (Renyi.z_pos ..).ne']
  exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log
    (mul_pos (Renyi.z_pos ..) (Renyi.z_pos ..)) hz)) (by linarith)

include J in
lemma rate (l : ℝ) {q : ℝ} (hq : 1 < q) :
    h C l q ≤ h A l q + h B l q := by
  apply le_of_tendsto_of_tendsto' (Renyi.h_limit C l hq)
    ((Renyi.h_limit A l hq).add (Renyi.h_limit B l hq))
  intro n
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (J.entropy l hq n) (Nat.cast_nonneg _)

end Join
end
end Astra.Regularity
