import Renyi.FActive

/-! # A pathwise bound on active scales and exceptional scales -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

lemma telescope (f : ℕ → ℝ) {B : ℝ} (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ B)
    (k J : ℕ) : ∑ j ∈ range J, (f (j+k) - f j) ≤ k * B := by
  have he (j : ℕ) : f (j+k) - f j =
      ∑ i ∈ range k, (f (j+(i+1)) - f (j+i)) := by
    rw [sum_range_sub (fun i => f (j+i)),add_zero]
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => B) ?_).trans_eq ?_
  · intro i _
    simp only [add_comm _ i,show ∀ j, j + (i+1) = i+(j+1) from fun j => by omega]
    rw [sum_range_sub (fun j => f (i+j))]
    exact (sub_le_self _ (hn _)).trans (hu _)
  rw [sum_const,card_range,nsmul_eq_mul]

variable {Ω C : Type} [Fintype Ω] {P : Law Ω} {β L η B : ℝ}
  {X : Ω → ℝ} {g : Bool} {k M J : ℕ}

lemma info_bounds (hp : P.Full) (c : Ω → C) (x : Ω) :
    0 ≤ P.info c x ∧ P.info c x ≤ -log (P.w x) := by
  have ha : P.w x ≤ P.cell c x := by
    rw [← P.cell_sum]
    exact single_le_sum (fun y _ => P.pos y) (by simp)
  have hb : P.cell c x ≤ 1 := by
    rw [P.cell_eq]
    exact prob_one ..
  exact ⟨neg_nonneg.mpr (log_nonpos (P.cell_pos hp _ _).le hb),
    neg_le_neg (log_le_log (hp x) ha)⟩

lemma gain_sum (hp : P.Full) (hb : 1 < β) (g : Bool) (x : Ω) (k M J : ℕ)
    (hx : -log (P.w x) ≤ B) :
    ∑ j ∈ Ico M J, P.gain (label β X g j) (label β X g (j+k)) x ≤ k * B := by
  refine (sum_le_sum_of_subset_of_nonneg (t := range J)
    (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (fun i _ _ => P.gain_nonneg hp
      (label_nested hb (Nat.le_add_right i k)) x)).trans ?_
  simp only [P.gain_eq hp]
  exact telescope (fun i => P.info (label β X g i) x)
    (fun _ => (info_bounds hp _ _).1) (fun _ => (info_bounds hp _ _).2.trans hx) k J

lemma tally_either (hp : P.Full) (hb : 1 < β) (x : Ω) (M J : ℕ)
    (hx : -log (P.w x) ≤ B) (T : ℕ → Ω → Prop) {z : ℝ} (hz : 0 < z)
    (ht : ∀ j, T j x → ∃ g, z ≤ P.gain (label β X g j) (label β X g (j+k)) x) :
    ∑ j ∈ Ico M J, flag (T j x) ≤ 2*k*B / z := by
  let G := fun g j => P.gain (label β X g j) (label β X g (j+k)) x
  have hn (g j) : 0 ≤ G g j := P.gain_nonneg hp
    (label_nested hb (Nat.le_add_right j k)) x
  apply (le_div_iff₀ hz).mpr
  rw [sum_mul]
  refine (sum_le_sum (g := fun j => G false j + G true j) ?_).trans ?_
  · intro j _
    by_cases h : T j x
    · rw [flag_true h,one_mul]
      obtain ⟨g,hg⟩ := ht j h
      cases g
      · exact hg.trans (le_add_of_nonneg_right (hn ..))
      · exact hg.trans (le_add_of_nonneg_left (hn ..))
    rw [flag_false h,zero_mul]
    exact add_nonneg (hn ..) (hn ..)
  rw [sum_add_distrib]
  exact (add_le_add (gain_sum hp hb false x k M J hx) (gain_sum hp hb true x k M J hx)).trans_eq
    (by ring)

lemma active_tally (hp : P.Full) (hb : 1 < β) (hL : 0 < L) (hk : 1 ≤ η*β^k)
    (x : Ω) (M J : ℕ) (hx : -log (P.w x) ≤ B) :
    ∑ j ∈ Ico M J, flag (onEither P β X L η j x) ≤ 2*k*B / loss L := by
  apply tally_either hp hb x M J hx _ (loss_pos hL)
  rintro j ⟨g,hg⟩
  exact ⟨g,active_gain hp hb hk x hg⟩

lemma miss_tally (hp : P.Full) (hb : 1 < β) (hL : 0 < L) (hk : 1 ≤ η*β^k)
    (x : Ω) (M J : ℕ) (hx : -log (P.w x) ≤ B) :
    ∑ j ∈ Ico M J, flag (failEither P β X L η j x) ≤ 2*k*B / L := by
  apply tally_either hp hb x M J hx _ hL
  rintro j ⟨g,hg⟩
  exact ⟨g,miss_gain hp hb hk x hg⟩

end
end Astra.Free
