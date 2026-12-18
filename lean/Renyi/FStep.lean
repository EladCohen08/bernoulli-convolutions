import Renyi.FDecode

/-! # Conditional entropy of a coordinate at one level -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω C : Type} [Fintype Ω] {P : Law Ω} {m : ℕ}
    {r v : Ω → ℝ} {u w R M : ℝ} {a b e : Ω → Prop} {c : (Fin m → Ω) → C}

def bill (m : ℕ) (M R B A D E : ℝ) : ℝ :=
  R*(m*B + (m:ℝ)^2*(A*D)) + exp (-R)*M*(m*A) + (M*m+(m:ℝ)^2+M)*E

lemma some_le (P : Law Ω) (m : ℕ) (a : Ω → Prop) :
    (P.iid (Fin m)).pr (someOn m a) ≤ m * P.pr a := by
  have h := any_iid (ι := Fin m) P a
  rw [Fintype.card_fin] at h
  exact h

lemma step (hp : P.Full) (i : Fin m) (hu : Good u) (hw : 0 < w)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hc : ∀ x, ((branch c (fun y => code u r (y i)) x).card:ℝ) ≤ M)
    (hs : Reads c (someOn m a)) (ht : Reads c (alert m r))
    (hg : Reads c (guess u r v a i))
    (hr : ∀ y, ¬a y → ¬e y → m * |r y| ≤ 1/16)
    (hr' : ∀ y, ¬a y → ¬b y → m * |r y| ≤ 1/16)
    (hv : ∀ y, ¬b y → m * |v y| ≤ w) :
    (P.iid (Fin m)).CI c (fun x => code u r (x i)) ≤
      bill m M R (P.pr (border u w r a)) (P.pr a) (P.pr b) (P.pr e) := by
  let Q := P.iid (Fin m)
  let d := fun x : Fin m → Ω => code u r (x i)
  let S := someOn m a
  let T := alert m r
  have hq : Q.Full := P.iid_full hp
  have hz : Reads c (fun _ => (0:ℤ)) := fun _ _ _ => rfl
  have h1 : charge Q c d S ≤
      R*(m*P.pr (border u w r a) + (m:ℝ)^2*(P.pr a*P.pr b)) +
      exp (-R)*M*(m*P.pr a) := by
    refine (charge_le hq hs hg R hc).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ hR) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · refine (prob_le Q (fun _ => active_error hu hw i hr' hv)).trans
        ((union_le Q _ _).trans (add_le_add ?_ ?_))
      · exact some_le P m (border u w r a)
      · simpa only [Fintype.card_fin] using two_iid (ι := Fin m) P a b
    exact some_le P m a
  have h2 : charge Q c d (fun x => ¬S x ∧ T x) ≤ M * (m*P.pr e) := by
    have hl : Reads c (fun x => ¬S x ∧ T x) := by
      intro x y hx
      simp only
      rw [show S x = S y from hs _ _ hx,show T x = T y from ht _ _ hx]
    refine (charge_one hq hl hz hc).trans
      (mul_le_mul_of_nonneg_left ((prob_le Q (fun _ => alert_error hr)).trans ?_) hM)
    exact some_le P m e
  have h3 : charge Q c d (fun x => ¬S x ∧ ¬T x) ≤ ((m:ℝ)^2+M)*P.pr e := by
    have hl : Reads c (fun x => ¬S x ∧ ¬T x) := by
      intro x y hx
      simp only
      rw [show S x = S y from hs _ _ hx,show T x = T y from ht _ _ hx]
    apply charge_small hq hl hz hc hM (sq_nonneg _) (prob_nn ..) (prob_one ..)
    refine (prob_le Q (fun _ => quiet_error hu i hr)).trans ?_
    simpa only [Fintype.card_fin,pow_two] using two_iid (ι := Fin m) P e e
  rw [split_charge _ _ _ S T]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by unfold bill; ring)

lemma choose_offset (P : Law Ω) (r : Ω → ℝ) (a : Ω → Prop) {U : ℕ} (hu : 0 < U) :
    ∃ u, Good u ∧ P.pr (border u (mesh U) r a) ≤ P.pr a / U := by
  let f := fun j => P.pr (border (offset U j) (mesh U) r a)
  have hb : ∑ i ∈ range U, f i ≤ P.pr a := by
    unfold f Law.pr border
    rw [← P.sumE]
    apply P.mono
    intro x
    simp only [flag_and,← mul_sum]
    apply mul_le_of_le_one_right (flag_nonneg _)
    by_cases h : ∃ i ∈ range U, near (offset U i) (mesh U) (r x)
    · obtain ⟨i,hi,h⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · exact flag_one _
      intro j hj hne
      apply flag_false
      intro h'
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact offset_disjoint hl (mem_range.mp hi) h' h
      exact offset_disjoint hl (mem_range.mp hj) h h'
    push Not at h
    rw [sum_eq_zero (fun i hi => flag_false (h i hi))]
    exact zero_le_one
  by_contra! hn
  have gt : (∑ _i ∈ range U, P.pr a / U) < ∑ i ∈ range U, f i :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hu.ne') fun i hi =>
      hn _ (offset_good (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)] at gt
  exact gt.not_ge hb

end
end Astra.Free
