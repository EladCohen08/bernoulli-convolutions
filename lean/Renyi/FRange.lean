import Renyi.FHigh

/-! # Counting active times inside the observation horizon -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r K : ℕ} {S : Test A β δ}

lemma sum_intervals (f : ℕ → ℝ) (M N : ℕ) :
    ∑ i ∈ range (N*M), f i =
      ∑ l : Fin N, ∑ t ∈ Ico (l.val*M) ((l.val+1)*M), f t := by
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ t ∈ Ico (l*M) ((l+1)*M), f t)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,← ih,sum_range_add_sum_Ico _ (Nat.mul_le_mul_right _ (Nat.le_succ _))]

lemma late_count (l M K : ℕ) :
    ∑ t ∈ Ico (l*M) ((l+1)*M), flag (¬t+K ≤ (l+1)*M) ≤ K := by
  rw [sum_flags]
  have hs : (Ico (l*M) ((l+1)*M)).filter (fun t => ¬t+K ≤ (l+1)*M) ⊆
      Ico ((l+1)*M-K) ((l+1)*M) := by
    intro x hx
    simp only [mem_filter,mem_Ico] at hx ⊢
    omega
  apply Nat.cast_le.mpr
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

namespace Window
variable (W : Window S n r M J) (x : Fin N → Word α M) (v : Fin N → Fin (r+1))

def survey (W : Window S n r M J) (v : Fin N → Fin (r+1)) (b : Bool) : Schedule W N := ⟨v,b⟩
def weight (l : ℕ) (p : Bool × Fin K) :=
  (W.survey v p.1).hits (track M l p.2) x

lemma some_light (t : ℕ) (ht : t ∈ W.allTimes x v) : ∃ b, (W.survey v b).light t x := by
  obtain ⟨i,hi⟩ := (mem_cover _).mp ht
  obtain ⟨j,hj,⟨b,hb⟩,rfl⟩ := (W.times_iff x i (v i) t).mp hi
  refine ⟨b,i,Nat.add_le_add_left (mem_Ico.mp hj).1 _,?_⟩
  simp only [Schedule.age,Schedule.start,survey,Nat.add_sub_cancel_left,Schedule.piece]
  exact hb

lemma local_count (hk : Skip S K) (l : ℕ) :
    ∑ t ∈ Ico (l*M) ((l+1)*M), flag (t ∈ W.allTimes x v) ≤
      K + ∑ p : Bool × Fin K, W.weight x v l p := by
  let h := fun (p : Bool × Fin K) t =>
    if t+K ≤ (l+1)*M ∧ t%K = p.2.val then flag ((W.survey v p.1).light t x) else 0
  have hn (p t) : 0 ≤ h p t := by unfold h; split; exact flag_nonneg _; exact le_rfl
  have he (p : Bool × Fin K) : W.weight x v l p =
      ∑ t ∈ Ico (l*M) ((l+1)*M), h p t := by
    unfold weight Schedule.hits track
    rw [sum_filter]
  simp only [he]
  rw [sum_comm]
  refine le_trans ?_ (add_le_add (late_count l M K) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have hpos : 0 ≤ ∑ p, h p t := sum_nonneg fun _ _ => hn _ _
  by_cases hq : t+K ≤ (l+1)*M
  · refine le_trans ?_ (le_add_of_nonneg_left (flag_nonneg _))
    by_cases ht : t ∈ W.allTimes x v
    · obtain ⟨b,hb⟩ := W.some_light x v t ht
      let p : Bool × Fin K := (b,⟨t%K,Nat.mod_lt _ hk.pos⟩)
      refine le_trans ?_ (single_le_sum (f := fun p => h p t) (fun _ _ => hn _ _) (mem_univ p))
      simp [h,p,hq,hb,ht]
    rw [flag_false ht]
    exact hpos
  rw [flag_true hq]
  exact (flag_one _).trans (le_add_of_nonneg_right hpos)

lemma total_count (hk : Skip S K) :
    ((W.allTimes x v).card:ℝ) ≤
      J + N*(K:ℝ) + ∑ p : Bool × Fin K, ∑ i : Fin N, W.weight x v i.val p := by
  let f := fun t => flag (t ∈ W.allTimes x v)
  have he : (W.allTimes x v).card = ((range (N*M+J)).filter (fun t => t ∈ W.allTimes x v)).card :=
    congrArg Finset.card (by ext t; simp only [mem_filter]; exact (and_iff_right_of_imp
      (fun h => W.span x v h)).symm)
  rw [he,← sum_flags,sum_range_add,sum_intervals]
  have hh : ∑ t ∈ range J, f (N*M+t) ≤ J := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => flag_one _)).trans_eq ?_
    simp
  refine (add_le_add (sum_le_sum (fun i _ => W.local_count x v hk i.val)) hh).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
  ring

end Window
end
end Astra.Free
