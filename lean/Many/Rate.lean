import Many.Basic
import Overlap.Full

open MeasureTheory Filter Topology Real Finset
open scoped Classical ENNReal
namespace Astra.Many
open Information
open Overlap (observed excluded_budget volume_affine)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) (lam : ℝ)

lemma append_wt {n m : ℕ} (x : Fin n → α) (y : Fin m → α) :
    (letters A (n+m)).wt (Fin.append x y) =
      (letters A n).wt x * (letters A m).wt y := by
  unfold Tensor.Law.wt
  rw [Fin.prod_univ_add]
  simp [letters]

lemma append_value {n m : ℕ} (x : Fin n → α) (y : Fin m → α) :
    val A (n+m) lam (Fin.append x y) = val A n lam x + lam^n * val A m lam y := by
  unfold val term
  rw [Fin.sum_univ_add,mul_sum]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,pow_add,mul_assoc]

def prob (n : ℕ) := mass (letters A n).wt (val A n lam)
lemma prob_pos (n : ℕ) (x) : 0 < prob A lam n x :=
  mass_pos (positive A n) _ x

lemma prob_append {n m : ℕ} (x : Fin n → α) (y : Fin m → α) :
    prob A lam n x * prob A lam m y ≤
      prob A lam (n+m) (Fin.append x y) := by
  unfold prob mass
  rw [← (Fin.appendEquiv (α := α) n m).sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, append_value, append_wt]
  have h : 0 ≤ (letters A n).wt u * (letters A m).wt v :=
    mul_nonneg (positive A _ _).le (positive A _ _).le
  split_ifs <;> simp_all only [zero_mul,mul_zero,le_refl]
  grind

theorem subadditive : Subadditive (entropy A lam) := by
  intro n m
  unfold entropy observed
  rw [← (Fin.appendEquiv (α := α) n m).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, append_wt]
  calc
    _ ≤ ∑ x, ∑ y, ((letters A n).wt x * (letters A m).wt y) *
        (-log (prob A lam n x) + -log (prob A lam m y)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (positive A _ _).le (positive A _ _).le)
      rw [← neg_add, ← log_mul (prob_pos A lam n x).ne' (prob_pos A lam m y).ne']
      exact neg_le_neg (log_le_log (mul_pos (prob_pos ..) (prob_pos ..)) (prob_append ..))
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, ← mul_sum, Tensor.Law.mass_one, mul_one]
        rfl
      · rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, ← sum_mul, Tensor.Law.mass_one, one_mul]
        rfl

theorem entropy_limit :
    Tendsto (fun n : ℕ => entropy A lam n / n) atTop (𝓝 (rate A lam)) := by
  have he : (subadditive A lam).lim = rate A lam := by
    rw [Subadditive.lim,rate,iInf]
    congr 1
    ext r
    constructor
    · rintro ⟨(_|n),hn,rfl⟩
      · simp at hn
      · exact ⟨n, by simp⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n+1,by simp,by simp⟩
  rw [← he]
  exact (subadditive A lam).tendsto_lim
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (entropy_nonneg ..) (by positivity)⟩

end
end Astra.Many
#print axioms Astra.Many.entropy_limit
