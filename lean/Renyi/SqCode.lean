import Renyi.SqRound

/-! # Successive quantizations along an expanding orbit -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type}

def steps (β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) := β^j * X x
def costs (k : ℝ → ℝ) (β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) := k (steps β X j x)
def digits (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) := symb a (steps β X j x)
def past (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) (i : ℕ) :=
  if i < j then digits a β X i x else 0
def basic (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) := round (β * (digits a β X j x:ℝ))
def width (β : ℝ) : ℝ := 2 * (⌈β⌉₊:ℝ) + 7

structure Controls (k : ℝ → ℝ) (C : ℝ) : Prop where
  const : 0 < C
  pos : ∀ x, 0 ≤ k x
  lower : ∀ x, gap x ^ 2 ≤ C * k x

/-- Quantitative branch separation input. -/
def Windows (β : ℝ) (k : ℝ → ℝ) (B L : ℕ) (a : ℝ) :=
  ∀ (x y : ℝ), 1/8 ≤ |x-y| → |x-y| ≤ 2*β → ∀ l ≥ L,
    a ≤ ∑ i ∈ bin B 0 l, (k (β^i*x) + k (β^i*y))

variable {k : ℝ → ℝ} {a β C : ℝ} {X : Ω → ℝ} {i j : ℕ}

lemma width_pos (β : ℝ) : 0 < width β := by unfold width; positivity
lemma steps_succ (β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) :
    steps β X (j+1) x = β * steps β X j x := by
  unfold steps
  rw [pow_succ',mul_assoc]

lemma past_read {x y : Ω} (he : past a β X j x = past a β X j y) (hi : i < j) :
    digits a β X i x = digits a β X i y := by simpa [past,hi] using congrFun he i

lemma past_ext {x y : Ω} (he : past a β X j x = past a β X j y)
    (hd : digits a β X j x = digits a β X j y) :
    past a β X (j+1) x = past a β X (j+1) y := by
  funext i
  rcases lt_trichotomy i j with hi|rfl|hi
  · simp [past,hi.trans (Nat.lt_succ_self j),past_read he hi]
  · simp [past,hd]
  simp [past,Nat.not_lt.mpr hi]

lemma past_nest (a β : ℝ) (X : Ω → ℝ) (j : ℕ) :
    Reads (past a β X (j+1)) (past a β X j) := by
  intro x y e
  funext i
  by_cases hi : i < j
  · simp [past,hi,past_read e (Nat.lt_succ_of_lt hi)]
  simp [past,hi]

lemma basic_reads (a β : ℝ) (X : Ω → ℝ) (j : ℕ) :
    Reads (past a β X (j+1)) (basic a β X j) := by
  intro x y e
  simp only [basic,past_read e (Nat.lt_succ_self j)]

lemma shared_past (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1) {x y : Ω}
    (he : past a β X j y = past a β X j x) :
    |steps β X j x - steps β X j y| ≤ 2*β := by
  cases j with
  | zero =>
    simp only [steps,pow_zero,one_mul]
    linarith [abs_sub (X x) (X y),hx x,hx y]
  | succ j =>
    have h := past_read he (Nat.lt_succ_self j)
    unfold digits at h
    have h1 := symb_bound ha (steps β X j y)
    rw [h] at h1
    have hp : 0 < β := by linarith
    rw [steps_succ,steps_succ,← mul_sub,abs_mul,abs_of_pos hp,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith [abs_sub_le (steps β X j x) (symb a (steps β X j x)) (steps β X j y),
      abs_sub_comm (steps β X j y) (symb a (steps β X j x)),symb_bound ha (steps β X j x)]

lemma code_spread {B L : ℕ} {b : ℝ} (hb : 1 < β) (ha : Good a)
    (hx : ∀ x, |X x| ≤ 1) (hc : Controls k C) (hB : 4 ≤ B) (hpos : 0 < b)
    (hw : Windows β k B L b) :
    Spread (past a β X) (costs k β X) B L b (64*C) := by
  refine ⟨hB,hpos,mul_pos (by norm_num) hc.const,fun _ _ => hc.pos _,?_⟩
  intro j x y he hn
  have hne : digits a β X j y ≠ digits a β X j x := fun h => hn (past_ext he h)
  rcases symb_sep ha hne with hy|hy
  · left
    unfold costs
    nlinarith only [hc.lower (steps β X j y),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hy 2]
  right
  intro l hl
  have h := hw _ _ hy (shared_past hb ha hx he) l hl
  apply h.trans_eq
  unfold bin
  rw [zero_add,zero_add,add_comm j,add_comm j,← sum_Ico_add]
  apply sum_congr rfl
  intro i _
  simp only [costs,steps,pow_add,mul_assoc,mul_left_comm (β^i) (β^j)]

lemma span (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1) (x : Ω) (j : ℕ) :
    |(digits a β X j x : ℝ) - (if j = 0 then 0 else (basic a β X (j-1) x:ℝ))| ≤
    (⌈β⌉₊:ℝ)+3 := by
  have h1 : β ≤ (⌈β⌉₊:ℝ) := Nat.le_ceil β
  cases j with
  | zero =>
    simp only [digits,steps,pow_zero,one_mul,↓reduceIte]
    rw [sub_zero]
    linarith [abs_sub_abs_le_abs_sub (symb a (X x):ℝ) (X x),
      abs_sub_comm (symb a (X x):ℝ) (X x),symb_bound ha (X x),hx x]
  | succ j =>
    have hp : 0 < β := by linarith
    have hh : |steps β X (j+1) x - β * (digits a β X j x:ℝ)| ≤ β * (3/4) := by
      rw [steps_succ,← mul_sub,abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (symb_bound ha _) hp.le
    have h2 := abs_sub_le (digits a β X (j+1) x : ℝ) (steps β X (j+1) x)
      (basic a β X j x)
    rw [abs_sub_comm _ (steps β X (j+1) x)] at h2
    have h3 := abs_sub_le (steps β X (j+1) x) (β * (digits a β X j x:ℝ))
      (basic a β X j x)
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    have h4 : |steps β X (j+1) x - digits a β X (j+1) x| ≤ 3/4 := symb_bound ha _
    have h5 : |β * (digits a β X j x:ℝ) - basic a β X j x| ≤ 1/2 := abs_sub_round _
    linarith only [h1,h2,h3,hh,h4,h5,hb]

variable [Fintype Ω]

lemma in_branch {A B : Type} {c : Ω → A} {d : Ω → B} {x : Ω} {t : B} :
    t ∈ branch c d x ↔ ∃ y, c y = c x ∧ d y = t := by simp [branch]

lemma digits_width (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1) (j : ℕ) (x : Ω) :
    ((branch (past a β X j) (digits a β X j) x).card:ℝ) ≤ width β := by
  let z : ℤ := if j = 0 then 0 else basic a β X (j-1) x
  let r : ℤ := (⌈β⌉₊:ℤ) + 3
  have hs : branch (past a β X j) (digits a β X j) x ⊆ Icc (z-r) (z+r) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    have h : |(digits a β X j y:ℝ) - (z:ℝ)| ≤ (r:ℝ) := by
      have hz : z = if j = 0 then 0 else basic a β X (j-1) y := by
        cases j with
        | zero => simp [z]
        | succ j =>
          simp only [z,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
          exact (basic_reads a β X j y x hy).symm
      rw [hz]
      push_cast [r]
      exact span hb ha hx y j
    have hh : |digits a β X j y - z| ≤ r := by exact_mod_cast h
    exact mem_Icc.mpr (by obtain ⟨h₁,h₂⟩ := abs_le.mp hh; omega)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Int.card_Icc]
  have hh : (z + r + 1 - (z-r)).toNat = 2 * ⌈β⌉₊ + 7 := by unfold r; omega
  rw [hh]
  simp [width]

lemma code_tree (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1) :
    Tree (past a β X) (width β) := by
  refine ⟨past_nest a β X,fun j x => ?_⟩
  apply le_trans _ (digits_width hb ha hx j x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun (t : ℕ → ℤ) => t j)
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    exact in_branch.mpr ⟨y,hy,by simp [past]⟩
  intro t ht u hu he
  obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
  obtain ⟨z,hz,rfl⟩ := in_branch.mp hu
  exact past_ext (hy.trans hz.symm) (by simpa [past] using he)

end
end Astra.Square
