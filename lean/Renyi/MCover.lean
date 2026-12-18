import Renyi.MCode

/-! # Counting finite observations using variable-length pieces -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
namespace Code
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    (P : Measure Ω) {b a : ℝ} {L M n : ℕ}

def paths (B : Set Ω) (n : ℕ) (r : ℝ) : Finset ℝ :=
  (C.pool n).filter fun z => ∃ x, C.read n x = z ∧ visits T B n x ≤ r

def combine (m : ℕ) (s t : Finset ℝ) := (s ×ˢ t).image (fun p => C.merge m p.1 p.2)

lemma combine_size (m : ℕ) (s t : Finset ℝ) :
    ((C.combine m s t).card:ℝ) ≤ (s.card:ℝ) * t.card := by
  exact_mod_cast (card_image_le.trans_eq (card_product s t) :
    (C.combine m s t).card ≤ s.card * t.card)

lemma path_mem (B : Set Ω) (n : ℕ) {r : ℝ} {x : Ω} (h : visits T B n x ≤ r) :
    C.read n x ∈ C.paths B n r := mem_filter.mpr ⟨C.mem n x,x,rfl,h⟩

lemma prefix_path (B : Set Ω) {r t : ℝ} {x : Ω} {m : ℕ} (h : visits T B n x ≤ r)
    (hm : m ≤ n) (hc : t ≤ visits T B m x) {s : Finset ℝ} (hs : C.read m x ∈ s) :
    C.read n x ∈ C.combine m s (C.paths B (n-m) (r-t)) := by
  have he : visits T B m x + visits T B (n-m) (T^[m] x) ≤ r := by
    rw [← visits_add,Nat.add_sub_of_le hm]
    exact h
  refine mem_image.mpr ⟨(C.read m x,C.read (n-m) (T^[m] x)),mem_product.mpr
    ⟨hs,C.path_mem B _ (by linarith)⟩,?_⟩
  exact (C.append m (n-m) x).symm.trans (by rw [Nat.add_sub_of_le hm])

lemma path_cover (hn : 0 < n) (hM : M ≤ n) (L : ℕ) (b r : ℝ) :
    let B := C.bad P b L M
    C.paths B n r ⊆ C.combine 1 (C.pool 1) (C.paths B (n-1) (r-1)) ∪
      (Icc L M).biUnion (fun m => C.combine m (C.common P b m) (C.paths B (n-m) r)) := by
  intro B z hz
  obtain ⟨_,x,rfl,hx⟩ := mem_filter.mp hz
  by_cases h : x ∈ B
  · refine mem_union_left _ (C.prefix_path B hx hn ?_ (C.mem 1 x))
    simp [visits,h]
  change ¬ ∀ m ∈ Icc L M, C.read m x ∉ C.common P b m at h
  push Not at h
  obtain ⟨m,hm,h⟩ := h
  refine mem_union_right _ (mem_biUnion.mpr ⟨m,hm,?_⟩)
  exact (sub_zero r) ▸ C.prefix_path B hx ((mem_Icc.mp hm).2.trans hM) (visits_nn _ _) h

lemma path_step (hn : 0 < n) (hM : M ≤ n) (L : ℕ) (b r : ℝ) :
    let B := C.bad P b L M
    ((C.paths B n r).card:ℝ) ≤
      ((C.pool 1).card:ℝ) * (C.paths B (n-1) (r-1)).card +
        ∑ m ∈ Icc L M, ((C.common P b m).card:ℝ) * (C.paths B (n-m) r).card := by
  intro B
  refine (Nat.cast_le.mpr (card_le_card (C.path_cover P hn hM L b r))).trans ?_
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (C.combine_size _ _ _) ((Nat.cast_le.mpr card_biUnion_le).trans ?_)
  rw [Nat.cast_sum]
  exact sum_le_sum fun _ _ => C.combine_size _ _ _

lemma short_paths (B : Set Ω) (ha : 0 ≤ a) {c : ℝ} (hc : 0 ≤ c) (hn : n ≤ M) (r : ℝ) :
    ((C.paths B n r).card:ℝ) ≤ exp (C.size*M + a*n + c*r) := by
  rcases le_or_gt 0 r with hr|hr
  · refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ((C.count n).trans ?_)
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (n:ℝ) ≤ M) C.size_nn
    exact exp_le_exp.mpr (by linarith only [ht,mul_nonneg ha (Nat.cast_nonneg n),mul_nonneg hc hr])
  have he : C.paths B n r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_,x,_,hx⟩ := mem_filter.mp hz
    exact hr.not_ge ((visits_nn n x).trans hx)
  rw [he,card_empty,Nat.cast_zero]
  exact (exp_pos _).le

end
end Code
end Astra.Stationary
