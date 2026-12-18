import Renyi.VFamily

/-! # From two-step contraction to subexponential concentration -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter
namespace Path
variable {k : ℝ → ℝ} {K b ε : ℝ}

lemma two_step (k : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    partition k (n+2) z = ∑ i : Letter, exp (-k (step i z)) *
      ∑ j : Letter, exp (-k (step j (step i z))) * partition k n (step j (step i z)) := by
  simp_rw [show n+2 = n+1+1 by rfl,part_succ k (n+1),part_succ k n]

lemma part_two (k : ℝ → ℝ) (z : ℝ) :
    partition k 2 z = ∑ i : Letter, exp (-k (step i z)) *
      ∑ j : Letter, exp (-k (step j (step i z))) := by
  simp only [two_step k 0,part_zero,mul_one]

lemma part_contract (h : Suitable k K) (hb : 0 ≤ b)
    (ht : ∀ z ∈ Set.Icc (0:ℝ) 2, partition k 2 z ≤ exp (2*b)) (n : ℕ)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    partition k n z ≤ 3 * exp (b*n) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    match n with
    | 0 => rw [part_zero]; norm_num
    | 1 =>
      rw [part_succ]
      simp only [part_zero,mul_one]
      refine (sum_le_card_nsmul univ _ 1 (fun i _ => exp_le_one_iff.mpr
        (neg_nonpos.mpr (h.nonneg _)))).trans ?_
      simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,Nat.cast_one,Letter]
      exact le_mul_of_one_le_right (by norm_num) (one_le_exp hb)
    | n+2 =>
      have he : partition k (n+2) z ≤ partition k 2 z * (3*exp (b*n)) := by
        rw [two_step,part_two,sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_assoc (exp _),sum_mul]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (ih n (by omega) _ (step_range j (step_range i hz)))
          (exp_pos _).le
      refine he.trans ((mul_le_mul_of_nonneg_right (ht z hz) (by positivity)).trans_eq ?_)
      rw [Nat.cast_add,Nat.cast_ofNat,mul_left_comm,← exp_add,mul_add,add_comm (2*b),mul_comm b 2]

lemma Suitable.sparse (h : Suitable k K) (hb : 0 ≤ b) (hb' : b < log 2)
    (ht : ∀ z ∈ Set.Icc (0:ℝ) 2, partition k 2 z ≤ exp (2*b)) :
    h.family.Sparse ((log 2-b)/4) := by
  filter_upwards [eventually_slope (show 0 < (log 2-b)/2 by linarith) (log 3)] with n hn
  rw [h.total]
  refine (part_contract h hb ht n _ (Set.left_mem_Icc.mpr (by norm_num))).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_exp]
  linarith

end Path

end
end Astra.Dyad
