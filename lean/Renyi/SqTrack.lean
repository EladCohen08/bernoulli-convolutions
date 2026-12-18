import Renyi.SqCode

/-! # Controlling the one-path terms in the addition argument -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} {k : ℝ → ℝ} {X : Ω → ℝ} {a β C : ℝ}

def err (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) :=
  β * (steps β X j x - digits a β X j x)
def pen (β C : ℝ) := 100 * β^2 * C

lemma pen_pos (hb : 1 < β) (hc : 0 < C) : 0 < pen β C := by
  have : 0 < β := by linarith
  unfold pen
  positivity

lemma err_sq_tight (ha : Good a) (hc : Controls k C) (β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) :
    err a β X j x ^ 2 ≤ 9*β^2*C * costs k β X j x := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (symb_error ha (steps β X j x)) 2
  rw [sq_abs,mul_pow] at h1
  unfold err digits costs
  rw [mul_pow]
  have h2 := hc.lower (steps β X j x)
  have h4 : (steps β X j x - symb a (steps β X j x))^2 ≤ 9*(C*k (steps β X j x)) :=
    by linarith only [h1,h2]
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg β)]

lemma default_miss (hb : 1 < β) (ha : Good a) (hc : Controls k C) (X : Ω → ℝ)
    (j : ℕ) (x : Ω) :
    flag (digits a β X (j+1) x ≠ basic a β X j x) ≤
      pen β C * (costs k β X j x + costs k β X (j+1) x) := by
  have hp := pen_pos hb hc.const
  have h1 : 0 ≤ costs k β X j x := hc.pos _
  have h2 : 0 ≤ costs k β X (j+1) x := hc.pos _
  by_cases he : digits a β X (j+1) x = basic a β X j x
  · rw [flag_false (not_not.mpr he)]
    positivity
  rw [flag_true he]
  let y := steps β X (j+1) x
  let z := symb a y
  let t := β * (digits a β X j x:ℝ)
  have h3 : 1/2 ≤ |t-z| := by
    by_contra! ht
    have hh := abs_lt.mp ht
    exact he (round_eq_iff.mpr (show t ∈ Set.Ico ((z:ℝ)-1/2) ((z:ℝ)+1/2)
      from ⟨by linarith,by linarith⟩)).symm
  have h4 : (t-z)^2 ≤ 2 * (y-z)^2 + 2 * (y-t)^2 := by nlinarith [sq_nonneg (y-z+(y-t))]
  have h5 := pow_le_pow_left₀ (abs_nonneg _) (symb_error ha y) 2
  rw [sq_abs,mul_pow] at h5
  have h6 : y-t = err a β X j x := by unfold y t err; rw [steps_succ,mul_sub]
  have h7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h3 2
  rw [sq_abs] at h7
  rw [h6] at h4
  have h8' := err_sq_tight ha hc β X j x
  have h9 : C*k y ≤ β^2*C*k y := by
    have hu := mul_nonneg hc.const.le (hc.pos y)
    nlinarith only [le_mul_of_one_le_left hu (show 1 ≤ β^2 by nlinarith)]
  change 1 ≤ pen β C * (costs k β X j x + k y)
  change (y-(z:ℝ))^2 ≤ _ at h5
  unfold pen
  linarith only [h4,h5,h7,h8',h9,hc.lower y,sq_nonneg (err a β X j x),sq_nonneg (gap y)]

variable [Fintype Ω] {P : Law Ω}

def engaged (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (T : ℝ) (j : ℕ) :=
  P.active (past a β X (j+1)) (digits a β X (j+1)) (basic a β X j) T

lemma engaged_le (hp : P.Full) (hb : 1 < β) (ha : Good a) (hc : Controls k C)
    (X : Ω → ℝ) (T : ℝ) (j : ℕ) :
    P.pr (engaged P a β X T j) ≤ exp T * pen β C *
    (P.E (costs k β X j) + P.E (costs k β X (j+1))) := by
  refine (P.active_le hp _ _ (basic_reads a β X j) T).trans ?_
  rw [mul_assoc,← P.add,← P.mul (pen β C)]
  exact mul_le_mul_of_nonneg_left (P.mono (default_miss hb ha hc X j)) (exp_pos _).le

lemma engaged_sum (hp : P.Full) (hb : 1 < β) (ha : Good a) (hc : Controls k C)
    (X : Ω → ℝ) (T : ℝ) (n : ℕ) :
    (∑ j ∈ range n, P.pr (engaged P a β X T j)) ≤
      (2 * exp T * pen β C) * W P (costs k β X) (n+1) := by
  refine (sum_le_sum (s := range n) fun j _ => engaged_le hp hb ha hc X T j).trans ?_
  rw [← mul_sum,sum_add_distrib]
  let f := fun j => P.E (costs k β X j)
  have hn (i : ℕ) : 0 ≤ f i := P.nonneg fun _ => hc.pos _
  have h1 : ∑ j ∈ range n, f j ≤ ∑ j ∈ range (n+1), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hn _)
  have h2 : ∑ j ∈ range n, f (j+1) ≤ ∑ j ∈ range (n+1), f j := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (hn 0)
  have he := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_pos (exp_pos T) (pen_pos hb hc.const)).le
  unfold W
  unfold f at he
  linarith only [he]

lemma rare_steps (hp : P.Full) (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1)
    {B L S : ℕ} {b D : ℝ} (hspr : Spread (past a β X) (costs k β X) B L b D)
    (hs : 6 ≤ S) (hsm : 12*width β ≤ S) (hsd : 6*(width β*b*D) ≤ S) (hL : L ≤ S)
    (n : ℕ) :
    let T := 64 * log B * S
    (∑ j ∈ range n, P.E (P.rare (past a β X (j+1)) (digits a β X (j+1)) T)) ≤
      (2048 * log B / b) * W P (costs k β X) (n+1) + 256 * log B * width β := by
  intro T
  let c := past a β X
  let b' := digits a β X
  let U := fun j => P.E (P.rare (c j) (b' j) T)
  have he (j : ℕ) : P.inc (c j) (b' j) = P.gain (c j) (c (j+1)) := by
    ext x
    have h1 : Reads (pair (c j) (b' j)) (c (j+1)) :=
      fun _ _ e => past_ext (Prod.mk.inj e).1 (Prod.mk.inj e).2
    have h2 : Reads (c (j+1)) (pair (c j) (b' j)) := (past_nest a β X j).both
      fun _ _ e => past_read e (Nat.lt_succ_self j)
    unfold Law.inc Law.gain Law.prob Law.chance
    rw [le_antisymm (P.cell_mono h1 x) (P.cell_mono h2 x)]
  apply le_trans _ (hspr.rare (code_tree hb ha hx) hp (width_pos β) hs hsm hsd hL (n+1))
  change ∑ j ∈ range n, U (j+1) ≤ _
  have ht : ∑ j ∈ range n, U (j+1) ≤ ∑ j ∈ range (n+1), U j := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (P.nonneg (P.rare_nn hp _ _ _))
  apply ht.trans_eq
  refine sum_congr rfl fun j _ => P.cong fun x => ?_
  rw [Law.rare,he]

end
end Astra.Square
