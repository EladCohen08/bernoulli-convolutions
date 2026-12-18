import Renyi.RRare
import Renyi.SqLossSum

/-! # Conditional information loss after time zero -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section
variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {a β C T w δ R : ℝ}
    {z : (ι → Ω) → Z} {approx : Z → ℝ} {j : ℕ}

lemma tail_coord (hb : 1 < β) (ha : Good a) (X : Ω → ℝ)
    (i : ι) (j : ℕ) (x : ι → Ω) :
    ((branch (fun y => past a β X (j+1) (y i))
      (fun y => digits a β X (j+1) (y i)) x).card:ℝ) ≤ width β := by
  apply le_trans _ (tail_width hb ha X j (x i))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b ht
  obtain ⟨y,hy,hy'⟩ := in_branch.mp ht
  exact in_branch.mpr ⟨y i,hy,hy'⟩

theorem charge_next (hp : P.Full) (hb : 1 < β) (ha : Good a)
    (hc : Controls k C) (i : ι)
    (hδ : Fintype.card ι * P.E (costs k β X j) ≤ δ) (hw : 0 < w)
    (hz : ∀ x, |(∑ l, steps β X (j+1) (x l)) - approx (z x)| ≤ w)
    (ht : 1 ≤ T) (hr : 0 ≤ R) :
    loss P a β X z (j+1) i ≤
      2 * rareBill P a β X T (j+1) +
      overhead β C δ R w * P.pr (engaged P a β X T j) +
      R * border P a w β X (j+1) := by
  let Q := P.iid ι
  let e := history z a β X (j+1)
  let c := past a β X (j+1)
  let d := digits a β X (j+1)
  let u := basic a β X j
  let v := predicted P z approx a β X j i
  have h1 : loss P a β X z (j+1) i = Q.CI e (fun y => d (y i)) := by
    apply Q.CI_eq_of (P.iid_full hp)
    · intro x y he hd
      exact past_ext (history_read z a β X _ i x y he) hd
    intro x y _ hn
    exact past_read hn (Nat.lt_succ_self _)
  have h2 := Q.predict (R := R) (P.iid_full hp) (fun y => d (y i))
    (history_read z a β X (j+1) i)
    (u := fun y => u (y i)) (fun _ _ eq => basic_reads a β X j _ _ eq)
    (predicted_read P z approx a β X j i) ht (tail_coord hb ha X i j)
  have h3 := prediction_prob ha hc i hδ hw hz (engaged P a β X T j)
  have h4 : Q.pr (fun y => engaged P a β X T j (y i)) =
      P.pr (engaged P a β X T j) :=
    P.marginal i (fun y => flag (engaged P a β X T j y))
  have he (y : ι → Ω) : Q.active (fun y => c (y i)) (fun y => d (y i))
      (fun y => u (y i)) T y = engaged P a β X T j (y i) := P.coord_active i c d u T y
  rw [h1]
  apply h2.trans
  change 2 * Q.E (Q.rare (fun y => c (y i)) (fun y => d (y i)) T) +
    exp (-R) * width β * Q.pr (Q.active (fun y => c (y i)) (fun y => d (y i)) (fun y => u (y i)) T)
    + R * Q.pr (fun y => Q.active (fun y => c (y i)) (fun y => d (y i))
       (fun y => u (y i)) T y ∧ d (y i) ≠ v y) ≤ _
  have h5 := funext he
  rw [h5,h4]
  have hrb : Q.E (Q.rare (fun y => c (y i)) (fun y => d (y i)) T) =
      rareBill P a β X T (j+1) := P.coord_rare i c d T
  rw [hrb]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hr)).trans ?_
  unfold overhead border
  apply le_of_eq
  ring

end
end Astra.Translate
