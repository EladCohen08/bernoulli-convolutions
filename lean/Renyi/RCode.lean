import Renyi.SqTrack

/-! # Branching after the first quantization, with arbitrary initial support -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {Ω : Type} {k : ℝ → ℝ} {a β C : ℝ} {X : Ω → ℝ} {j : ℕ}

def prev (a β : ℝ) (X : Ω → ℝ) (j : ℕ) := past a β X (j+1)
def nextCost (k : ℝ → ℝ) (β : ℝ) (X : Ω → ℝ) (j : ℕ) := costs k β X (j+1)

lemma close (hb : 1 < β) (ha : Good a) {x y : Ω}
    (he : prev a β X j y = prev a β X j x) :
    |steps β X (j+1) x - steps β X (j+1) y| ≤ 2*β := by
  have h : digits a β X j y = digits a β X j x := past_read he (Nat.lt_succ_self j)
  unfold digits at h
  have h1 := symb_bound ha (steps β X j y)
  rw [h] at h1
  have hp : 0 < β := by linarith
  rw [steps_succ,steps_succ,← mul_sub,abs_mul,abs_of_pos hp,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [abs_sub_le (steps β X j x) (symb a (steps β X j x)) (steps β X j y),
    abs_sub_comm (steps β X j y) (symb a (steps β X j x)),symb_bound ha (steps β X j x)]

lemma tail_spread {B L : ℕ} {b : ℝ} (hb : 1 < β) (ha : Good a)
    (hc : Controls k C) (hB : 4 ≤ B) (hpos : 0 < b)
    (hw : Windows β k B L b) :
    Spread (prev a β X) (nextCost k β X) B L b (64*C) := by
  refine ⟨hB,hpos,mul_pos (by norm_num) hc.const,fun _ _ => hc.pos _,?_⟩
  intro j x y he hn
  have hne : digits a β X (j+1) y ≠ digits a β X (j+1) x := fun h => hn (past_ext he h)
  rcases symb_sep ha hne with hy|hy
  · left
    unfold nextCost costs
    nlinarith only [hc.lower (steps β X (j+1) y),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) hy 2]
  right
  intro l hl
  have h := hw _ _ hy (close hb ha he) l hl
  apply h.trans_eq
  unfold bin
  rw [zero_add,zero_add,add_comm j (B^_),add_comm j (B^_),← sum_Ico_add]
  apply sum_congr rfl
  intro i _
  simp only [nextCost,costs,steps,add_assoc,pow_add,mul_assoc,mul_left_comm (β^i) (β^j)]

lemma tail_span (hb : 1 < β) (ha : Good a) (x : Ω) (j : ℕ) :
    |(digits a β X (j+1) x:ℝ) - (basic a β X j x:ℝ)| ≤ (⌈β⌉₊:ℝ)+3 := by
  have h1 : β ≤ (⌈β⌉₊:ℝ) := Nat.le_ceil β
  have hp : 0 < β := by linarith
  have hh : |steps β X (j+1) x - β * (digits a β X j x:ℝ)| ≤ β * (3/4) := by
    rw [steps_succ,← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (symb_bound ha _) hp.le
  have h2 := abs_sub_le (digits a β X (j+1) x : ℝ) (steps β X (j+1) x)
    (basic a β X j x)
  rw [abs_sub_comm _ (steps β X (j+1) x)] at h2
  have h3 := abs_sub_le (steps β X (j+1) x) (β * (digits a β X j x:ℝ))
    (basic a β X j x)
  have h4 : |steps β X (j+1) x - digits a β X (j+1) x| ≤ 3/4 := symb_bound ha _
  have h5 : |β * (digits a β X j x:ℝ) - basic a β X j x| ≤ 1/2 := abs_sub_round _
  linarith only [h1,h2,h3,hh,h4,h5,hb]

variable [Fintype Ω]

lemma tail_width (hb : 1 < β) (ha : Good a) (X : Ω → ℝ) (j : ℕ) (x : Ω) :
    ((branch (past a β X (j+1)) (digits a β X (j+1)) x).card:ℝ) ≤ width β := by
  let z := basic a β X j x
  let r : ℤ := (⌈β⌉₊:ℤ) + 3
  have hs : branch (past a β X (j+1)) (digits a β X (j+1)) x ⊆ Icc (z-r) (z+r) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    have h : |(digits a β X (j+1) y:ℝ) - (z:ℝ)| ≤ (r:ℝ) := by
      rw [show z = basic a β X j y from (basic_reads a β X j y x hy).symm]
      push_cast [r]
      exact tail_span hb ha y j
    have hh : |digits a β X (j+1) y - z| ≤ r := by exact_mod_cast h
    exact mem_Icc.mpr (by obtain ⟨h₁,h₂⟩ := abs_le.mp hh; omega)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Int.card_Icc]
  have hh : (z + r + 1 - (z-r)).toNat = 2 * ⌈β⌉₊ + 7 := by unfold r; omega
  rw [hh]
  simp [width]

lemma tail_tree (hb : 1 < β) (ha : Good a) (X : Ω → ℝ) :
    Tree (prev a β X) (width β) := by
  refine ⟨fun j => past_nest a β X (j+1),fun j x => ?_⟩
  apply le_trans _ (tail_width hb ha X j x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun (t : ℕ → ℤ) => t (j+1))
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    exact in_branch.mpr ⟨y,hy,by simp [prev,past]⟩
  intro t ht u hu he
  obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
  obtain ⟨z,hz,rfl⟩ := in_branch.mp hu
  exact past_ext (j := j+1) (hy.trans hz.symm) (by simpa [prev,past] using he)

end
end Astra.Translate
