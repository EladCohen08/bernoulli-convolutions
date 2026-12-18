import Overlap.Entropy
import Mathlib.Analysis.Subadditive

/-! # Entropy rate as an actual limit
Subadditivity only uses independence and the concatenation identity.
No algebraic or separation hypothesis is involved. -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Overlap
open Information
noncomputable section
variable {p : ℝ} (hp : 0 < p) (hu : p < 1) (lam : ℝ)
lemma positive (n : ℕ) (x : Fin n → Bool) : 0 < (coin n p hp hu).wt x :=
  prod_pos fun i _ => by simp only [coin]; split <;> linarith

lemma append_wt {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    (coin (n+m) p hp hu).wt (Fin.append x y) =
      (coin n p hp hu).wt x * (coin m p hp hu).wt y := by
  unfold Tensor.Law.wt
  rw [Fin.prod_univ_add]
  simp [coin]

lemma append_value {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    value (n+m) lam (Fin.append x y) = value n lam x + lam^n * value m lam y := by
  unfold value Information.digits
  rw [Fin.sum_univ_add,mul_sum]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,pow_add,mul_assoc]

def prob (n : ℕ) := mass (coin n p hp hu).wt (value n lam)
lemma prob_pos (n : ℕ) (x) : 0 < prob hp hu lam n x :=
  mass_pos (positive hp hu n) _ x

lemma prob_append {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    prob hp hu lam n x * prob hp hu lam m y ≤
      prob hp hu lam (n+m) (Fin.append x y) := by
  unfold prob mass
  rw [← (Fin.appendEquiv (α := Bool) n m).sum_comp, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, append_value, append_wt]
  have h : 0 ≤ (coin n p hp hu).wt u * (coin m p hp hu).wt v :=
    mul_nonneg (positive hp hu _ _).le (positive hp hu _ _).le
  split_ifs <;> simp_all only [zero_mul,mul_zero,le_refl]
  grind

theorem subadditive : Subadditive (entropy hp hu lam) := by
  intro n m
  unfold entropy observed
  rw [← (Fin.appendEquiv (α := Bool) n m).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, append_wt]
  calc
    _ ≤ ∑ x, ∑ y, ((coin n p hp hu).wt x * (coin m p hp hu).wt y) *
        (-log (prob hp hu lam n x) + -log (prob hp hu lam m y)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (positive hp hu _ _).le (positive hp hu _ _).le)
      rw [← neg_add, ← log_mul (prob_pos hp hu lam n x).ne' (prob_pos hp hu lam m y).ne']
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
    Tendsto (fun n : ℕ => entropy hp hu lam n / n) atTop (𝓝 (rate hp hu lam)) := by
  have he : (subadditive hp hu lam).lim = rate hp hu lam := by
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
  exact (subadditive hp hu lam).tendsto_lim
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (entropy_nonneg ..) (by positivity)⟩

end
end Astra.Overlap
#print axioms Astra.Overlap.entropy_limit
