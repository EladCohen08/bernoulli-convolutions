import Renyi.RCode
import Renyi.SqLoss

/-! # Loss at the first quantization and in the remaining orbit -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {P : Law Ω}
    {k : ℝ → ℝ} {X : Ω → ℝ} {a β C : ℝ}
omit [Fintype ι] [DecidableEq ι] in
lemma tail_rare (hp : P.Full) (hb : 1 < β) (ha : Good a) (hn : ∀ x, 0 ≤ k x)
    {B L S : ℕ} {b D : ℝ} (hspr : Spread (prev a β X) (nextCost k β X) B L b D)
    (hs : 6 ≤ S) (hsm : 12*width β ≤ S) (hsd : 6*(width β*b*D) ≤ S) (hL : L ≤ S)
    (n : ℕ) :
    let T := 64 * log B * S
    (∑ j ∈ range n, P.E (P.rare (past a β X (j+1)) (digits a β X (j+1)) T)) ≤
      (2048 * log B / b) * W P (costs k β X) (n+1) + 256 * log B * width β := by
  intro T

  let c := past a β X
  let b' := digits a β X
  have he (j : ℕ) : P.inc (c j) (b' j) = P.gain (c j) (c (j+1)) := by
    ext x
    have h1 : Reads (pair (c j) (b' j)) (c (j+1)) :=
      fun _ _ e => past_ext (Prod.mk.inj e).1 (Prod.mk.inj e).2
    have h2 : Reads (c (j+1)) (pair (c j) (b' j)) := (past_nest a β X j).both
      fun _ _ e => past_read e (Nat.lt_succ_self j)
    unfold Law.inc Law.gain Law.prob Law.chance
    rw [le_antisymm (P.cell_mono h1 x) (P.cell_mono h2 x)]

  have hh := hspr.rare (tail_tree hb ha X) hp (width_pos β) hs hsm hsd hL n
  have ht : W P (nextCost k β X) n ≤ W P (costs k β X) (n+1) := by
    rw [W,W,sum_range_succ']
    exact le_add_of_nonneg_right (P.nonneg fun _ => hn _)
  have h0 : 0 ≤ 2048 * log B / b :=
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast
      (show 1 ≤ B by have := hspr.base; omega)))) hspr.apos.le
  refine le_trans ?_ (hh.trans (add_le_add (mul_le_mul_of_nonneg_left ht h0) le_rfl))
  apply le_of_eq
  refine sum_congr rfl fun j _ => P.cong fun x => ?_
  rw [Law.rare,he]
  rfl

lemma zero_cost (hp : P.Full) (ha : Good a) (β : ℝ) (X : Ω → ℝ)
    (z : (ι → Ω) → Z) (i : ι) :
    loss P a β X z 0 i ≤ P.H (fun x => ⌊X x⌋) + log 2 := by
  have hi := P.iid_full (ι := ι) hp
  apply ((P.iid ι).CI_le_H hi _ _).trans
  have he : (P.iid ι).H (fun x => past a β X (0+1) (x i)) = P.H (past a β X 1) := by
    refine Eq.trans ?_ (P.marginal i (P.info (past a β X 1)))
    apply Law.cong
    intro x
    rw [Law.info,Law.info,P.coord_cell]
  rw [he]
  refine (P.H_split hp _ _).trans (add_le_add le_rfl ?_)
  apply P.CI_card hp _ _ (by norm_num)
  intro x
  let d := ⌊X x⌋
  have h : (branch (fun y => ⌊X y⌋) (past a β X 1) x).card ≤ (Icc d (d+1)).card := by
    apply card_le_card_of_injOn (fun t : ℕ → ℤ => t 0)
    · intro t ht
      obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
      change ⌊X y⌋ = d at hy
      simp only [past,zero_lt_one,ite_true,digits,steps,pow_zero,one_mul,symb]
      rw [Finset.mem_coe,mem_Icc,← hy]
      exact ⟨Int.floor_mono (by linarith [ha.1]),Int.floor_le_iff.mpr
        (by push_cast; linarith [Int.lt_floor_add_one (X y),ha.2])⟩
    intro t ht u hu he
    obtain ⟨y,_,rfl⟩ := in_branch.mp ht
    obtain ⟨w,_,rfl⟩ := in_branch.mp hu
    exact past_ext (j := 0) (by funext j; simp [past]) (by simpa [past] using he)
  rw [Int.card_Icc,show (d+1+1-d).toNat=2 by omega] at h
  exact_mod_cast h

end
end Astra.Translate
