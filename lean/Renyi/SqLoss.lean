import Renyi.SqDecode

/-! # One-step information loss for independent copies -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {a β C T w δ R : ℝ}
    {z : (ι → Ω) → Z} {approx : Z → ℝ} {j : ℕ}

def loss (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (z : (ι → Ω) → Z) (j : ℕ) (i : ι) :=
  (P.iid ι).CI (history z a β X j) (fun x => past a β X (j+1) (x i))

lemma coord_width (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1)
    (i : ι) (j : ℕ) (x : ι → Ω) :
    ((branch (fun y => past a β X j (y i))
      (fun y => digits a β X j (y i)) x).card:ℝ) ≤ width β := by
  apply le_trans _ (digits_width hb ha hx j (x i))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b ht
  obtain ⟨y,hy,hy'⟩ := in_branch.mp ht
  exact in_branch.mpr ⟨y i,hy,hy'⟩

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
lemma history_read (z : (ι → Ω) → Z) (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) :
    Reads (history z a β X j) (fun x => past a β X j (x i)) :=
  fun _ _ e => congrFun (Prod.mk.inj e).2 i

lemma loss_zero (hp : P.Full) (hb : 1 < β) (ha : Good a) (hx : ∀ x, |X x| ≤ 1)
    (z : (ι → Ω) → Z) (i : ι) :
    loss P a β X z 0 i ≤ log (width β) := by
  apply (P.iid ι).CI_card (P.iid_full hp) _ _ (width_pos β)
  intro x
  apply le_trans _ ((code_tree hb ha hx).width 0 (x i))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨y,hy,hy'⟩ := in_branch.mp ht
  exact in_branch.mpr ⟨y i,history_read z a β X 0 i y x hy,hy'⟩

def border (P : Law Ω) (a w β : ℝ) (X : Ω → ℝ) (j : ℕ) :=
  P.pr (fun x => near a w (steps β X j x))

def rareBill (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (T : ℝ) (j : ℕ) :=
  P.E (P.rare (past a β X j) (digits a β X j) T)

def overhead (β C δ R w : ℝ) := exp (-R) * width β + R * pen β C * δ / w^2

theorem loss_step (hp : P.Full) (hb : 1 < β) (ha : Good a)
    (hx : ∀ x, |X x| ≤ 1) (hc : Controls k C) (i : ι)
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
    (predicted_read P z approx a β X j i) ht (coord_width hb ha hx i (j+1))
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

lemma border_exists (hc : Controls k C) (P : Law Ω) (β : ℝ) (X : Ω → ℝ)
    (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ a : ℝ, Good a ∧ (∑ j ∈ range n, border P a (mesh m) β X (j+1)) ≤
      (64*C/m)*W P (costs k β X) (n+1) := by
  let F := fun i j => border P (offset m i) (mesh m) β X j
  have H (j : ℕ) : (∑ i ∈ range m, F i j) ≤ 64 * C * P.E (costs k β X j) := by
    unfold F border Law.pr
    rw [← P.sumE,← P.mul]
    apply P.mono
    intro x
    exact (offset_sum hm (steps β X j x)).trans (by
      unfold costs
      linarith only [hc.lower (steps β X j x)])
  have H2 : (∑ i ∈ range m, ∑ j ∈ range (n+1), F i j) ≤
      ∑ _i ∈ range m, (64*C/m)*W P (costs k β X) (n+1) := by
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul]
    apply (sum_le_sum (s := range (n+1)) (fun j _ => H j)).trans_eq
    rw [← mul_sum,W]
    field_simp
  obtain ⟨i,hi,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') H2
  refine ⟨_,offset_good (mem_range.mp hi),?_⟩
  rw [sum_range_succ'] at h
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ F i 0 from
    P.nonneg fun _ => flag_nonneg _)) h

end
end Astra.Square
