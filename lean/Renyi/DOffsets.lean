import Renyi.DTree

/-! # Charging all offsets of a fixed block length -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

def tally (L : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if L = 0 ∨ n < L then 0 else tally L u (n-L) + u (n-L)
termination_by n
decreasing_by omega

variable {L n : ℕ} {u : ℕ → ℝ}

lemma tally_init (h : n < L) : tally L u n = 0 := by
  rw [tally,ite_eq_left (Or.inr h)]

lemma tally_step (h : 0 < L) (j : ℕ) : tally L u (j+L) = tally L u j + u j := by
  rw [tally,ite_eq_right (by omega),Nat.add_sub_cancel]

lemma tally_all (h : 0 < L) (u : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ range L, tally L u (n+r) = ∑ j ∈ range n, u j := by
  induction n with
  | zero =>
    simp only [zero_add,range_zero,sum_empty]
    exact sum_eq_zero fun _ hr => tally_init (mem_range.mp hr)
  | succ n ih =>
    have hx := sum_range_succ' (fun r => tally L u (n+r)) L
    rw [sum_range_succ,ih,tally_step h] at hx
    simp only [Nat.add_zero] at hx
    rw [sum_range_succ]
    simp_rw [Nat.succ_add]
    simp only [← Nat.add_assoc] at hx
    linarith

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  (P : Law Ω) (X : Ω → ℤ) {τ K : ℝ} {f : ℕ → ℤ → ℝ} {A η C : ℝ}

def credit (τ K η : ℝ) (L n : ℕ) (x : ι → Ω) :=
  exp (η*L*tally L (fun j => mixed P X τ K j x) n)

omit [DecidableEq ι] in
lemma credit_reads (h : 0 < L) (n : ℕ) :
    Reads (seenAt ι X n) (credit P X τ K η L n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y e
    rcases lt_or_ge n L with hn|hn
    · rw [credit,credit,tally_init hn,tally_init hn]
    obtain ⟨j,rfl⟩ : ∃ j, n = j+L := ⟨n-L,by omega⟩
    have hx : seenAt ι X j x = seenAt ι X j y :=
      funext fun i => low_of (Nat.le_add_right j L) (congrFun e i)
    have he := ih j (by omega) x y hx
    rw [credit,credit,tally_step h,tally_step h,mul_add,mul_add,exp_add,exp_add,
      mixed_reads P X le_rfl x y hx]
    exact congrArg (· * _) he

def Compatible (τ K : ℝ) (L : ℕ) :=
  ∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (P : Law Ω) (X : Ω → ℤ), P.Full → ∀ j (x : ι → Ω), K ≤ turns P X τ j x →
      ∀ r : ℤ, ((P.iid ι).given (seenAt ι X j) x).pr
        (fun y => low L (after X j y) = low L r) ≤ 2 / 2^L

lemma Tree.charge_step (h : Tree f A η C L) (hp : P.Full) (ha : 0 ≤ A) (hm : Compatible τ K L)
    (j : ℕ) (r : ℤ) (x : ι → Ω) :
    exp (η*L*mixed P X τ K j x) *
      ((P.iid ι).given (seenAt ι X j) x).E (fun y => f (j+L) (shifted X r y)) ≤
        exp (A*L) * f j (shifted X r x) := by
  by_cases he : K ≤ turns P X τ j x
  · rw [mixed,flag_true he,mul_one]
    refine (mul_le_mul_of_nonneg_left (h.mix_step P X hp j r x (hm P X hp j x he))
      (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero]
    exact mul_le_mul_of_nonneg_right (one_le_exp (by positivity)) (h.nn ..)
  rw [mixed,flag_false he,mul_zero,exp_zero,one_mul,← Law.const ((P.iid ι).given _ x)
    (exp (A*L) * f j (shifted X r x))]
  apply (P.iid ι).given_mono (P.iid_full hp)
  intro y hy
  exact (h.step j _).trans_eq (congrArg (exp (A*L)*·) (h.shift_read X j r y x hy))

lemma Tree.credit_bound (h : Tree f A η C L) (hp : P.Full) (ha : 0 ≤ A) (hl : 0 < L)
    (hm : Compatible τ K L) (n : ℕ) (r : ℤ) :
    (P.iid ι).E (fun y => credit P X τ K η L n y * f n (shifted X r y)) ≤
      C * exp (A*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n L with hn|hn
    · apply Law.le
      intro x
      rw [credit,tally_init hn,mul_zero,exp_zero,one_mul]
      exact h.cap n _
    obtain ⟨j,rfl⟩ : ∃ j, n = j+L := ⟨n-L,by omega⟩
    let D := P.iid ι
    have hg : Reads (seenAt ι X j) (fun x => credit P X τ K η L (j+L) x) := by
      intro x y e
      change credit P X τ K η L (j+L) x = credit P X τ K η L (j+L) y
      rw [credit,credit,tally_step hl,tally_step hl,mul_add,mul_add,exp_add,exp_add,
        mixed_reads P X le_rfl x y e]
      exact congrArg (· * _) (credit_reads P X hl j x y e)
    rw [← D.tower_mul (P.iid_full hp) hg]
    refine le_trans (b := D.E (fun x => exp (A*L) * (credit P X τ K η L j x * f j (shifted X r x)))) ?_ ?_
    · apply Law.mono
      intro x
      have hh := mul_le_mul_of_nonneg_left (h.charge_step P X hp ha hm j r x)
        (show 0 ≤ credit P X τ K η L j x from (exp_pos _).le)
      rw [credit,tally_step hl,mul_add,exp_add,mul_assoc,mul_left_comm (exp (A*L))]
      exact hh
    rw [D.mul,Nat.cast_add,mul_add,exp_add]
    exact (mul_le_mul_of_nonneg_left (ih j (by omega)) (exp_pos _).le).trans_eq (by ring)

end
end Astra.Dyad
