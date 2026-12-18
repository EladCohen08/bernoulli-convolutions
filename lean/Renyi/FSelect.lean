import Renyi.FBasic

/-! # A common mask from one choice per block -/
open Finset Function
open scoped Classical
namespace Astra.Free
noncomputable section
variable {I D : Type} [Fintype I] (F : I → D → Finset ℕ)
def cover (v : I → D) := univ.biUnion fun i => F i (v i)
def rest (v : I → D) (i : I) := (univ.erase i).biUnion fun j => F j (v j)
def privateTimes (v : I → D) (i : I) := cover F v \ rest F v i

lemma mem_cover {v : I → D} {t : ℕ} : t ∈ cover F v ↔ ∃ i, t ∈ F i (v i) := by
  simp [cover]

lemma mem_rest {v : I → D} {t : ℕ} {i : I} :
    t ∈ rest F v i ↔ ∃ j, j ≠ i ∧ t ∈ F j (v j) := by
  simp [rest]

lemma rest_subset (v : I → D) (i : I) : rest F v i ⊆ cover F v := by
  intro t ht
  obtain ⟨j,_,hj⟩ := (mem_rest F).mp ht
  exact (mem_cover F).mpr ⟨j,hj⟩

lemma private_sum (v : I → D) :
    ∑ i, (privateTimes F v i).card ≤ (cover F v).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun _ _ => sdiff_subset)
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro t h1 h2
  obtain ⟨k,hk⟩ := (mem_cover F).mp (mem_sdiff.mp h1).1
  have he : k = i := Classical.byContradiction fun h => (mem_sdiff.mp h1).2 ((mem_rest F).mpr ⟨k,h,hk⟩)
  exact (mem_sdiff.mp h2).2 ((mem_rest F).mpr ⟨k,by rwa [he],hk⟩)

lemma private_bound (v : I → D) (hv : ∀ u, (cover F u).card ≤ (cover F v).card)
    (i : I) (d : D) :
    (F i d \ cover F v).card ≤ (privateTimes F v i).card := by
  let u := update v i d
  have h : (F i d \ cover F v) ∪ rest F v i ⊆ cover F u := by
    intro t ht
    rcases mem_union.mp ht with h1|h2
    · exact (mem_cover F).mpr ⟨i,by simpa only [u,update_self] using (mem_sdiff.mp h1).1⟩
    obtain ⟨j,hj,ht⟩ := (mem_rest F).mp h2
    exact (mem_cover F).mpr ⟨j,by simpa only [u,update_of_ne hj] using ht⟩
  have hd : Disjoint (F i d \ cover F v) (rest F v i) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (rest_subset F v i h2)
  have hh := (card_le_card h).trans (hv u)
  rw [card_union_of_disjoint hd] at hh
  rw [privateTimes,card_sdiff_of_subset (rest_subset F v i)]
  omega

theorem select [Fintype D] [Nonempty D] :
    ∃ v : I → D, ∑ x : I × D, (F x.1 x.2 \ cover F v).card ≤
      Fintype.card D * (cover F v).card := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v => (cover F v).card) univ_nonempty
  refine ⟨v,?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun d _ =>
    private_bound F v (fun u => hv u (mem_univ u)) i d).trans ?_
  simp only [sum_const,card_univ,smul_eq_mul,← mul_sum]
  exact Nat.mul_le_mul_left _ (private_sum F v)

end
end Astra.Free
