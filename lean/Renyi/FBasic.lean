import Renyi.SqCopies

/-! # Probability bounds for families of independent finite samples -/
open Finset Real
open scoped Classical
namespace Astra.Free
open Square
noncomputable section
variable {Ω ι A : Type} [Fintype Ω] (P : Law Ω)

lemma prob_nn (a : Ω → Prop) : 0 ≤ P.pr a := P.nonneg fun _ => flag_nonneg _
lemma prob_one (a : Ω → Prop) : P.pr a ≤ 1 := P.le fun _ => flag_one _
lemma prob_le {a b : Ω → Prop} (h : ∀ x, a x → b x) :
    P.pr a ≤ P.pr b := P.mono fun x => flag_mono (h x)

lemma union_le (a b : Ω → Prop) :
    P.pr (fun x => a x ∨ b x) ≤ P.pr a + P.pr b := by
  unfold Law.pr
  rw [← P.add]
  apply P.mono
  intro x
  by_cases ha : a x
  · rw [flag_true ha]
    exact (flag_one _).trans (le_add_of_nonneg_right (flag_nonneg _))
  simp [ha]

lemma exists_le [Fintype ι] (a : ι → Ω → Prop) :
    P.pr (fun x => ∃ i, a i x) ≤ ∑ i, P.pr (a i) := by
  unfold Law.pr
  rw [← P.sumE]
  apply P.mono
  intro x
  by_cases h : ∃ i, a i x
  · obtain ⟨i,hi⟩ := h
    exact (flag_one _).trans ((flag_true hi).ge.trans
      (single_le_sum (f := fun j => flag (a j x)) (fun _ _ => flag_nonneg _) (mem_univ i)))
  rw [flag_false h]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma union_pair [Fintype ι] (a b : ι → Ω → Prop) :
    P.pr (fun x => ∃ i j, i ≠ j ∧ a i x ∧ b j x) ≤
      ∑ i, ∑ j, P.pr (fun x => i ≠ j ∧ a i x ∧ b j x) :=
  (exists_le P _).trans (sum_le_sum fun _ _ => exists_le P _)

variable [Fintype ι] [DecidableEq ι]

lemma any_iid (a : Ω → Prop) :
    (P.iid ι).pr (fun x => ∃ i, a (x i)) ≤ Fintype.card ι * P.pr a := by
  refine (exists_le (P.iid ι) (fun i x => a (x i))).trans_eq ?_
  have he (i : ι) := P.marginal i (fun x => flag (a x))
  simp only [Law.pr,he,sum_const,card_univ,nsmul_eq_mul]

lemma two_iid (a b : Ω → Prop) :
    (P.iid ι).pr (fun x => ∃ i j, i ≠ j ∧ a (x i) ∧ b (x j)) ≤
      (Fintype.card ι:ℝ)^2 * (P.pr a * P.pr b) := by
  have he : (Fintype.card ι:ℝ)^2 * (P.pr a * P.pr b) =
      ∑ _i : ι, ∑ _j : ι, P.pr a * P.pr b := by
    simp only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc]
  rw [he]
  refine (union_pair (P.iid ι) (fun i x => a (x i)) (fun i x => b (x i))).trans ?_
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    have hz : (P.iid ι).pr (fun x => i ≠ i ∧ a (x i) ∧ b (x i)) ≤ 0 :=
      (P.iid ι).le fun _ => (flag_false (fun h => h.1 rfl)).le
    exact hz.trans (mul_nonneg (prob_nn P a) (prob_nn P b))
  simp only [Law.pr,flag_and,flag_true h,one_mul]
  rw [P.independent i (fun x => flag (a x)) (g := fun x => flag (b (x j)))
    (fun x y => by rw [Function.update_of_ne (Ne.symm h)]),P.marginal j (fun x => flag (b x))]

omit [DecidableEq ι] in
lemma card_entropy (h : P.Full) (f : Ω → A) (c : Ω → ι) (hr : Reads c f) :
    P.H f ≤ log (Fintype.card ι) := by
  obtain ⟨x,_⟩ : ∃ x : Ω, 0 < P.w x := by
    by_contra! hn
    have hc := sum_nonpos (s := univ) (fun x _ => hn x)
    rw [P.total] at hc
    exact one_pos.not_ge hc
  have : Nonempty ι := ⟨c x⟩
  have hM : 0 < (Fintype.card ι:ℝ) := by positivity
  refine (P.H_mono h hr).trans ?_
  have ht := P.CI_card h (fun _ => ()) c hM fun x => Nat.cast_le.mpr (card_le_univ _)
  rwa [P.CI_refined h (fun _ _ _ => rfl),P.H_const,sub_zero] at ht

end
end Astra.Free
