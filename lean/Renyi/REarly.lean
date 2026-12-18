import Renyi.RAmplify

/-! # Controlling shifts by backward charges and two unit intervals -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {β A : ℝ} {k : ℝ → ℝ}
    {X : Ω → ℝ} {m n N : ℕ}

def Early (β : ℝ) (k : ℝ → ℝ) (A : ℝ) (X : Ω → ℝ) (N : ℕ) :=
  ∀ j ≤ N, ∀ x, (∑ i ∈ range j, k (β⁻¹^i * X x)) ≤ A

def Pair (X : Ω → ℝ) :=
  ∃ v : Bool → ℝ, ∀ x, ∃ b, |X x - v b| ≤ 1

omit [Fintype Ω] in
lemma Early.mono (h : Early β k A X N) (hm : m ≤ N) : Early β k A X m :=
  fun j hj => h j (hj.trans hm)

lemma first_level (hb : 1 < β) (h : Tidy β k A) (P : Law Ω) (hx : Early β k A X m)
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
  exact add_le_add h1 (h2.trans (hx m le_rfl x))

omit [Fintype Ω] in
lemma first_path (hb : 1 < β) (h : Tidy β k A) (hx : Early β k A X m)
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
    have h1 := hx (i.val+1) i.isLt x
    rw [← sum_range_reflect] at h1
    simp only [Nat.add_sub_cancel] at h1
    apply le_trans _ h1
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => h.pos _)
  intro v u
  change v ≤ ∑ j ∈ range (n+1), g j ∧ (∑ j ∈ range (n+1), g j) ≤ v + A
  rw [he]
  exact ⟨le_add_of_nonneg_left (sum_nonneg fun _ _ => h.pos _),
    by rw [add_comm]; exact add_le_add le_rfl hh⟩

lemma first_profile (hb : 1 < β) (h : Tidy β k A) (hx : Early β k A X m)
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
  · exact Q.mono fun i => P.mono fun x => (first_path hb h hx i (i.isLt.le.trans hm) x).1
  rw [← Q.const A,← Q.add]
  apply Q.mono
  intro i
  rw [← P.const A,← P.add]
  exact P.mono fun x => (first_path hb h hx i (i.isLt.le.trans hm) x).2


lemma roll_count (hb : 1 < β) (hp : P.Full) (hx : Pair X) [NeZero m] :
    first ((Law.uniform (Fin m)).prod P) (roll β X) ≤ log 6 + log m := by
  let Q := (Law.uniform (Fin m)).prod P
  obtain ⟨v,hv⟩ := hx
  let S := univ.biUnion fun i : Fin m × Bool =>
    Icc (⌊β⁻¹^i.1.val * v i.2⌋-1) (⌊β⁻¹^i.1.val * v i.2⌋+1)
  have ht (x : Fin m × Ω) : ⌊roll β X x⌋ ∈ S := by
    obtain ⟨b,hb'⟩ := hv x.2
    refine mem_biUnion.mpr ⟨(x.1,b),mem_univ _,?_⟩
    let y := β⁻¹^x.1.val * v b
    have hp' : 0 < β := by linarith
    have he : |roll β X x-y| ≤ 1 := by
      unfold y roll
      rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^x.1.val)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ hb.le))).trans hb'
    obtain ⟨h1,h2⟩ := abs_le.mp he
    change ⌊roll β X x⌋ ∈ Icc (⌊y⌋-1) (⌊y⌋+1)
    rw [mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le y]
    apply Int.floor_le_iff.mpr
    push_cast
    linarith [Int.lt_floor_add_one y]
  refine (Q.H_small (Law.prod_full _ _ Law.uniform_full hp) _ S ht).trans ?_
  have hs : (S.card:ℝ) ≤ 6*m := by
    have hh : S.card ≤ ∑ _ : Fin m × Bool, 3 := by
      refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
      rw [Int.card_Icc]; omega
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      smul_eq_mul] at hh
    exact_mod_cast (show S.card ≤ 6*m by omega)
  have hsm : 0 < (S.card:ℝ) := by
    have hne : Nonempty Ω := by
      by_contra! hno
      have h := P.total
      simp at h
    obtain ⟨x⟩ := hne
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,ht (0,x)⟩)
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  rw [← log_mul (by norm_num) hm.ne']
  exact log_le_log hsm hs

end
end Astra.Translate
