import Renyi.FiKraft

/-! # Real cylinders as witnesses to nonmerging -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

def piece (A : Alphabet α) (l : ℝ) (w : ℕ × ℝ) :=
  branch (law A l).support (l^w.1) w.2

def occupied (A : Alphabet α) (l : ℝ) (S : Finset (ℕ × ℝ)) :=
  ⋃ w ∈ S, piece A l w

lemma piece_compact (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (w : ℕ × ℝ) :
    IsCompact (piece A l w) := branch_compact (compact_support A hl hu) _ _

lemma occupied_compact (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (S : Finset (ℕ × ℝ)) :
    IsCompact (occupied A l S) := S.isCompact_biUnion fun w _ => piece_compact A hl hu w

lemma occupied_sub (hl : l ≠ 0) (hu : |l| < 1) (hS : front A l S) :
    occupied A l S ⊆ (law A l).support := by
  refine Set.iUnion₂_subset fun w hw => ?_
  obtain ⟨u,_,he⟩ := mem_image.mp (hS.1 w hw).2
  rintro _ ⟨y,hy,rfl⟩
  rw [← he]
  exact insert_word hl hu u hy

lemma piece_bound (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (w : ℕ × ℝ) :
    piece A l w ⊆ closedBall w.2 (radius |l| w.1) := by
  rintro _ ⟨y,hy,rfl⟩
  rw [coding A hl hu] at hy
  obtain ⟨ω,rfl⟩ := hy
  have h := signed_error A rfl hu 0 ω
  simp only [Many.partialSum,range_zero,sum_empty,sub_zero,radius,pow_zero,one_mul] at h
  rw [mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma descendants_piece (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (n : ℕ) (w : ℕ × ℝ) :
    ↑(descendants A l n w) ⊆ piece A l w := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  exact ⟨_,prefix_support A hl hu u,rfl⟩

lemma disjoint_apart (hl : l ≠ 0) (hu : |l| < 1) (hd : Disjoint (piece A l w) (piece A l z)) :
    apart A l w z := by
  intro n _ _
  rw [Finset.disjoint_left]
  exact fun _ hw hz => Set.disjoint_left.mp hd (descendants_piece A hl hu n w hw)
    (descendants_piece A hl hu n z hz)

lemma piece_mem (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (w : ℕ × ℝ) :
    w.2 ∈ piece A l w := by
  have he : 0 ∈ (law A l).support := by
    rw [coding A hl hu]
    exact ⟨fun _ => A.left,by simp [Many.series,A.zero]⟩
  exact ⟨0,he,by simp⟩

omit [MeasurableSingletonClass α] in
lemma piece_occupied (A : Alphabet α) (l : ℝ) (hw : w ∈ S) :
    piece A l w ⊆ occupied A l S := Set.subset_iUnion₂_of_subset w hw (Set.Subset.refl _)

end
end Astra.Fibres
