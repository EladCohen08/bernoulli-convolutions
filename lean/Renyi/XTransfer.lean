import Renyi.VBound

/-! # A positive transfer inequality gives the translated estimate -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
open Filter
variable {k Q H : ℝ → ℝ} {K r η : ℝ}

/-- H is an upper bound for the normalized weighted path counts, obtained by
summing the auxiliary function Q over the branches of the ternary tree. -/
structure Transfer (k Q H : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  lt : r < 2
  bound : ∀ z, 1 ≤ H z
  trace : ∀ z, ∑ i : Letter, Q (step i z) = H z
  majorant : ∀ z, exp (-k z)*H z ≤ r*Q z

lemma Transfer.estimate (ht : Transfer k Q H r) (n : ℕ) (z : ℝ) :
    partition k n z ≤ H z * r^n := by
  induction n generalizing z with
  | zero => rw [part_zero,pow_zero,mul_one]; exact ht.bound z
  | succ n ih =>
    rw [part_succ,pow_succ',← ht.trace,sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_comm (Q _)]
    exact mul_le_mul_of_nonneg_right (ht.majorant _) (pow_nonneg ht.pos.le n)

lemma Suitable.sparse_of_transfer (h : Suitable k K) (ht : Transfer k Q H r) :
    ∃ η : ℝ, 0 < η ∧ h.family.Sparse η := by
  have hb := log_lt_log ht.pos ht.lt
  refine ⟨(log 2-log r)/4,by linarith,?_⟩
  filter_upwards [eventually_slope (show 0 < (log 2-log r)/2 by linarith) (log (H 0))] with n hn
  rw [h.total]
  have hp := zero_lt_one.trans_le (ht.bound 0)
  have hr := ht.pos
  refine (ht.estimate n 0).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul hp.ne' (by positivity),log_pow,log_exp]
  linarith

lemma Suitable.translated_of_sparse (h : Suitable k K) (hs : h.family.Sparse η) (hη : 0 < η) :
    Translated (3/2) k := by
  intro ε he
  obtain ⟨C,hC,hw⟩ := h.family.uniform hs hη he
  refine ⟨exp K * 9*C,by positivity,?_⟩
  intro n z s hs
  refine (sum_le_sum fun i (_ : i ∈ s) => h.last n i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((h.arc_sum n z s hs).trans
    (sum_le_card_nsmul _ _ _ fun r _ => hw n (-r))) (exp_pos _).le).trans_eq ?_
  rw [arc_size,nsmul_eq_mul]
  norm_num
  ring

theorem Suitable.translated_of_transfer (h : Suitable k K) (ht : Transfer k Q H r) :
    Translated (3/2) k := by
  obtain ⟨η,hη,hs⟩ := h.sparse_of_transfer ht
  exact h.translated_of_sparse hs hη

end Path

end
end Astra.Dyad
