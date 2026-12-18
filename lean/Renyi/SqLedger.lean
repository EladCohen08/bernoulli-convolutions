import Renyi.SqRewards

/-! # Exponential moment bound for the delayed tests -/
open Real Finset Function
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {B r g C : ℝ} {X : Ω → ℝ}
    {J : Finset ℕ} {d T : ℕ}

lemma reward_late (h : Sieve P B X J r g C) (z : ℝ) {i j : Fin T} (x : Fin T → Ω)
    (hd : 0 < d) (hij : i.val+d = j.val) :
    (P.given (seen B X J d) (x i)).E (fun y => P.E
      (fun v => reward P B X J r g d z j.val (update (update x i y) j v))) ≤ 2*C := by
  let Q := P.given (seen B X J d) (x i)
  let a := -(B^d * X (x i)) - target B X J d z j x
  let f := fun y v => hit B (B^d * X y + a + X v)
  have h1 : Q.E (fun y => P.E (f y)) ≤ C := by
    apply Q.le
    intro y
    simpa only [f,sub_neg_eq_add,add_comm (X _)] using h.ordinary (-(B^d*X y+a))
  rw [two_mul]
  apply le_trans _ (add_le_add h1 (h.later d hd (x i) a))
  change _ ≤ Q.E _ + exp g * Q.E _
  rw [← Q.mul,← Q.add]
  apply Q.mono
  intro y
  rw [← P.mul,← P.add]
  apply P.mono
  intro v
  have hne : i ≠ j := by intro e; subst j; omega
  rw [reward,credit_eq P _ hij j.isLt,update_of_ne hne,update_self]
  refine (mul_le_mul (bump _ _) (check_pair h.delays h.base h.support z hd hij x y v)
    (flag_nonneg _) (by have := flag_nonneg (release P B X J r d y); positivity)).trans_eq ?_
  unfold f a
  ring

lemma fresh_ledger (d : ℕ) (z : ℝ) (j : Fin T)
    (x : Fin T → Ω) :
    P.E (fun v => ledger P B X J r g d z (j.val+1) (update x j v)) =
      ledger P B X J r g d z j.val x *
      P.E (fun v => reward P B X J r g d z j.val (update x j v)) := by
  rw [← P.mul]
  apply P.cong
  intro v
  change (∏ t ∈ range (j.val+1), _) = _
  rw [prod_range_succ]
  exact congrArg (· * _) (ledger_change P x v (by omega : j.val ≤ j.val+d)
    (by omega) (i := j) (B := B) (X := X) (J := J) (r := r) (g := g) (z := z))

lemma step (h : Sieve P B X J r g C) (d : ℕ) (z : ℝ) (j : Fin T) :
    (P.iid (Fin T)).E (ledger P B X J r g d z (j.val+1)) ≤
      (P.iid (Fin T)).E (ledger P B X J r g d z j.val) * (2*C) := by
  let Y := ledger P B X J r g d z j.val (T := T)
  let U := fun x => P.E (fun v => reward P B X J r g d z j.val (update x j v))
  rw [← P.resample j]
  simp_rw [fresh_ledger]
  change (P.iid (Fin T)).E (fun x => Y x * U x) ≤ _
  rw [← Law.mul']
  by_cases he : d = 0 ∨ j.val < d
  · apply Law.mono
    intro x
    apply mul_le_mul_of_nonneg_left _ (ledger_nn P x)
    rcases he with he|he
    · subst d; exact reward_now h z j x
    exact reward_early h d z j x he
  let i : Fin T := ⟨j.val-d,by omega⟩
  have hi : i.val + d = j.val := by unfold i; simp; omega
  rw [← resample_partial P h.full i (seen B X J d)]
  apply Law.mono
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reward_late h z x
    (by omega : 0 < d) hi) (ledger_nn P x))
  rw [← Law.mul]
  exact (P.given_cong h.full fun y hy => congrArg (· * U (update x i y))
    (ledger_change P x y hi.ge (fun _ => hy))).le

theorem ledger_bound (h : Sieve P B X J r g C) (d : ℕ) (z : ℝ) :
    (P.iid (Fin T)).E (ledger P B X J r g d z T) ≤ (2*C)^T := by
  suffices ∀ t ≤ T, (P.iid (Fin T)).E (ledger P B X J r g d z t) ≤ (2*C)^t from
    this T le_rfl
  intro t ht
  induction t with
  | zero => rw [pow_zero]; exact Law.le _ fun x => by simp [ledger]
  | succ t ih =>
    rw [pow_succ]
    exact (step h d z ⟨t,ht⟩).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by have := h.pos; positivity))

end
end Astra.Square.Delay
#print axioms Astra.Square.Delay.ledger_bound
