import Renyi.SqShiftBlock

/-! # Charging each successful test at its release time -/
open Real Finset Function
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω) {B r g C : ℝ} {X : Ω → ℝ}
    {J : Finset ℕ} {d t j T : ℕ} {z : ℝ}

def credit (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r g : ℝ) (d j : ℕ) (x : Fin T → Ω) :=
  if hj : d ≤ j ∧ j < T then
    g * flag (release P B X J r d (x ⟨j-d,by omega⟩))
  else 0

def reward (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r g : ℝ) (d : ℕ) (z : ℝ) (j : ℕ)
    (x : Fin T → Ω) :=
  exp (credit P B X J r g d j x) * check B X J d z j x

def ledger (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r g : ℝ) (d : ℕ) (z : ℝ) (t : ℕ)
    (x : Fin T → Ω) :=
  ∏ j ∈ range t, reward P B X J r g d z j x

lemma credit_nn (hg : 0 ≤ g) (d j : ℕ) (x : Fin T → Ω) :
    0 ≤ credit P B X J r g d j x := by
  unfold credit
  split
  · exact mul_nonneg hg (flag_nonneg _)
  exact le_rfl

lemma ledger_nn (x : Fin T → Ω) : 0 ≤ ledger P B X J r g d z t x :=
  prod_nonneg fun _ _ => mul_nonneg (exp_pos _).le (flag_nonneg _)

lemma ledger_change {i : Fin T} (x : Fin T → Ω) (y : Ω)
    (ht : t ≤ i.val+d) (hy : i.val < t → seen B X J d y = seen B X J d (x i)) :
    ledger P B X J r g d z t (update x i y) = ledger P B X J r g d z t x := by
  apply prod_congr rfl
  intro s hs
  have he := mem_range.mp hs
  have hh : held B X J d s i.val y = held B X J d s i.val (x i) := by
    rw [held,held]
    by_cases hi : s < i.val
    · simp only [ite_eq_left hi]
    rw [ite_eq_right hi,ite_eq_right hi,ite_eq_left (by omega : s < i.val+d),
      ite_eq_left (by omega : s < i.val+d)]
    exact approx_reads y _ (hy (by omega))
  have h : credit P B X J r g d s (update x i y) = credit P B X J r g d s x := by
    unfold credit
    split
    · next hj =>
      rw [update_of_ne (by intro hc; have := congrArg Fin.val hc; simp only at this; omega)]
    rfl
  rw [reward,reward,h,check,check,balance_same x y hh]

lemma resample_partial (hp : P.Full) {ι A : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : Ω → A) (f : (ι → Ω) → ℝ) :
    (P.iid ι).E (fun x => (P.given c (x i)).E (fun y => f (update x i y))) = (P.iid ι).E f := by
  rw [← P.resample i,← P.resample i f]
  apply Law.cong
  intro x
  simp only [update_self,update_idem]
  exact P.tower hp c _

lemma credit_eq {i : Fin T} (x : Fin T → Ω) (hij : i.val+d = j) (hj : j < T) :
    credit P B X J r g d j x = g * flag (release P B X J r d (x i)) := by
  have h : d ≤ j ∧ j < T := by omega
  rw [credit,dite_eq_left h,show (⟨j-d,by omega⟩:Fin T) = i from Fin.ext (by simp; omega)]

lemma bump (g : ℝ) (p : Prop) :
    exp (g * flag p) ≤ 1 + exp g * flag p := by
  by_cases h : p
  · rw [flag_true h,mul_one,mul_one]; linarith
  rw [flag_false h,mul_zero,exp_zero,mul_zero,add_zero]

variable {P}

lemma reward_early (h : Sieve P B X J r g C) (d : ℕ) (z : ℝ) (j : Fin T) (x : Fin T → Ω)
    (hj : j.val < d) :
    P.E (fun y => reward P B X J r g d z j.val (update x j y)) ≤ 2*C := by
  refine le_trans ?_ ((h.ordinary (target B X J d z j x)).trans (by linarith [h.pos]))
  apply P.mono
  intro y
  rw [reward,credit,dite_eq_right (by omega),exp_zero,one_mul]
  exact check_fresh h.delays h.base h.support d z j x y

lemma reward_now (h : Sieve P B X J r g C) (z : ℝ) (j : Fin T) (x : Fin T → Ω) :
    P.E (fun y => reward P B X J r g 0 z j.val (update x j y)) ≤ 2*C := by
  let a := target B X J 0 z j x
  rw [two_mul]
  apply le_trans _ (add_le_add (h.ordinary a) (h.now a))
  rw [← P.mul,← P.add]
  apply P.mono
  intro y
  rw [reward,credit_eq P _ (Nat.add_zero j.val) j.isLt,update_self]
  refine (mul_le_mul (bump _ _) (check_fresh h.delays h.base h.support 0 z j x y)
    (flag_nonneg _) (by have := flag_nonneg (release P B X J r 0 y); positivity)).trans_eq ?_
  unfold a
  ring

end
end Astra.Square.Delay
