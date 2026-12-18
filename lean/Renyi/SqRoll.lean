import Renyi.SqMix

/-! # Entropy and cost profiles after averaging over shifts -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

structure Tidy (β : ℝ) (k : ℝ → ℝ) (A : ℝ) : Prop where
  apos : 1 ≤ A
  pos : ∀ t, 0 ≤ k t
  cap : ∀ t, k t ≤ A
  tail : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ 1 → (∑ i ∈ range n, k (β⁻¹^i*t)) ≤ A

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {β A : ℝ} {k : ℝ → ℝ}
    {X : Ω → ℝ} {m n : ℕ}

lemma profile_eq (P : Law Ω) (k : ℝ → ℝ) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :
    profile P k β X n = P.E (fun x => ∑ i ∈ range (n+1), k (β^i*X x)) := by
  rw [Law.sumE]
  rfl

lemma charge_le_profile (hb : 1 < β) (hn : ∀ t, 0 ≤ k t) (P : Law Ω) (X : Ω → ℝ) (n : ℕ) :
    P.E (fun x => charge β k n (steps β X n x)) ≤ profile P k β X n := by
  rw [profile_eq]
  apply P.mono
  intro x
  rw [steps,charge_steps (by linarith : 0 < β),sum_range_succ' (fun i => k (β^i * X x))]
  exact le_add_of_nonneg_right (hn _)

lemma profile_mono (hn : ∀ t, 0 ≤ k t) (P : Law Ω) (β : ℝ) (X : Ω → ℝ) :
    Monotone (profile P k β X) := by
  intro i j he
  unfold profile W
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ he))
    (fun _ _ _ => P.nonneg fun _ => hn _)

lemma profile_pos (hn : ∀ t, 0 ≤ k t) (P : Law Ω) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :
    0 ≤ profile P k β X n := by
  rw [profile_eq]
  exact P.nonneg fun _ => sum_nonneg fun _ _ => hn _

lemma profile_cap (h : Tidy β k A) (P : Law Ω) (X : Ω → ℝ) (n : ℕ) :
    profile P k β X n ≤ ((n:ℝ)+1)*A := by
  have ht := sum_le_sum (s := range (n+1)) fun j _ =>
    P.le (f := costs k β X j) fun _ => h.cap _
  simpa only [profile,W,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using ht

/-- Marginal cost, bounded uniformly in the index j by the average
budget over all shifts. -/
lemma roll_level (hb : 1 < β) (h : Tidy β k A) (P : Law Ω) (hx : ∀ x, |X x| ≤ 1)
    [NeZero m] (n j : ℕ) (hj : j ≤ n) :
    ((Law.uniform (Fin m)).prod P).E (costs k β (roll β X) j) ≤
      (profile P k β X n + A) / m := by
  rw [Law.prod_E,Law.swap,profile_eq]
  rw [← P.const A,← P.add,← P.div]
  apply P.mono
  intro x
  let f := fun i => k (if i ≤ j then β^(j-i)*X x else β⁻¹^(i-j)*X x)
  have he : (fun i : Fin m => costs k β (roll β X) j (i,x)) = (fun i => f i.val) := by
    funext i
    rw [costs,step_roll hb]
    rfl
  rw [he,Law.uniform_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let g := fun i => k (β^i*X x)
  let r := fun i => k (β⁻¹^i*X x)
  have h1 : ∑ i ∈ (range m).filter (fun i => i ≤ j), f i ≤ ∑ i ∈ range (n+1), g i := by
    have hinj : Set.InjOn (fun i => j-i) (↑((range m).filter (fun i => i ≤ j)) : Set ℕ) := by
      intro i hi l hl e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hl).2
      dsimp only at e
      omega
    rw [sum_congr rfl (g := fun i => g (j-i)) (fun i hi => by simp [f,g,(mem_filter.mp hi).2]),
      ← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _ => mem_range.mpr
      (by omega)) (fun i _ _ => h.pos _)
  have h2 : ∑ i ∈ (range m).filter (fun i => ¬ i ≤ j), f i ≤ ∑ i ∈ range m, r i := by
    have hinj : Set.InjOn (fun i => i-j) (↑((range m).filter (fun i => ¬ i ≤ j)) : Set ℕ) := by
      intro i hi l hl e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hl).2
      dsimp only at e
      omega
    rw [sum_congr rfl (g := fun i => r (i-j)) (fun i hi => by simp [f,r,(mem_filter.mp hi).2]),
      ← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.pos _)
    apply image_subset_iff.mpr
    exact fun i hi => mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hi).1))
  rw [← sum_filter_add_sum_filter_not (range m) (fun i => i ≤ j)]
  exact add_le_add h1 (h2.trans (h.tail m _ (hx x)))

omit [Fintype Ω] in
lemma roll_profile_one (hb : 1 < β) (h : Tidy β k A) (hx : ∀ x, |X x| ≤ 1)
    (i : Fin m) (hi : i.val ≤ n) (x : Ω) :
    let v := ∑ j ∈ range (n-i.val+1), k (β^j * X x)
    let u := ∑ j ∈ range (n+1), costs k β (roll β X) j (i,x)
    v ≤ u ∧ u ≤ v + A := by
  let g := fun j => costs k β (roll β X) j (i,x)
  let r := fun j => k (β⁻¹^j * X x)
  have he : ∑ j ∈ range (n+1), g j =
      (∑ j ∈ range i.val, r (i.val-j)) + ∑ j ∈ range (n-i.val+1), k (β^j * X x) := by
    conv_lhs =>
      rw [show n+1 = i.val + (n-i.val+1) by omega, sum_range_add]
    congr 1
    · exact sum_congr rfl fun j hj => by
        unfold g costs
        rw [step_roll hb,ite_eq_right (Nat.not_le.mpr (mem_range.mp hj))]
    exact sum_congr rfl fun j _ => by
      unfold g costs
      rw [step_roll hb]
      simp [steps]
  have hh : ∑ j ∈ range i.val, r (i.val-j) ≤ A := by
    have h1 := h.tail (i.val+1) _ (hx x)
    rw [← sum_range_reflect] at h1
    simp only [Nat.add_sub_cancel] at h1
    apply le_trans _ h1
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => h.pos _)
  intro v u
  change v ≤ ∑ j ∈ range (n+1), g j ∧ (∑ j ∈ range (n+1), g j) ≤ v + A
  rw [he]
  exact ⟨le_add_of_nonneg_left (sum_nonneg fun _ _ => h.pos _),
    by rw [add_comm]; exact add_le_add le_rfl hh⟩

lemma roll_profile (hb : 1 < β) (h : Tidy β k A) (hx : ∀ x, |X x| ≤ 1)
    [NeZero m] (hm : m ≤ n) (P : Law Ω) :
    let Q := Law.uniform (Fin m)
    let v := Q.E (fun i => profile P k β X (n-i.val))
    let u := profile (Q.prod P) k β (roll β X) n
    v ≤ u ∧ u ≤ v + A := by
  intro Q v u
  have he : u = Q.E (fun i => P.E (fun x => ∑ j ∈ range (n+1),
      costs k β (roll β X) j (i,x))) := by
    unfold u profile W
    rw [← Law.sumE,Law.prod_E]
  have he' : v = Q.E (fun i => P.E (fun x => ∑ j ∈ range (n-i.val+1), k (β^j * X x))) :=
    Q.cong fun _ => profile_eq ..
  rw [he,he']
  constructor
  · exact Q.mono fun i => P.mono fun x => (roll_profile_one hb h hx i (i.isLt.le.trans hm) x).1
  rw [← Q.const A,← Q.add]
  apply Q.mono
  intro i
  rw [← P.const A,← P.add]
  exact P.mono fun x => (roll_profile_one hb h hx i (i.isLt.le.trans hm) x).2

end
end Astra.Square
