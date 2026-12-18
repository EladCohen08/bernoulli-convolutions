import Renyi.FInsert
import Renyi.FSelect

/-! # Absolute time and windows inside a long word -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
open Orders (block)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
    {n M J N r : ℕ} {S : Test A β δ}

structure Window (S : Test A β δ) (n r M J : ℕ) : Prop where
  pos : 0 < n
  size : n+r=M
  later : M ≤ J
  resolved : Resolved β (block A β n) J
  gap : log 41 + (M-n:ℕ)*log β ≤ δ*n

def origin (M : ℕ) (i : ℕ) (d : ℕ) := i*M+d

namespace Window
variable (W : Window S n r M J)
include W

lemma length : n ≤ M := by have := W.size; omega
lemma short : r < M := by have := W.size; have := W.pos; omega
lemma positive : 0 < M := W.pos.trans_le W.length
lemma fits (d : Fin (r+1)) : d.val+n ≤ M := by have := W.size; omega
lemma start (i : ℕ) (d : Fin (r+1)) : origin M i d.val < (i+1)*M := by
  have hd : d.val < M := by have := W.short; omega
  unfold origin
  rw [Nat.add_mul,one_mul]
  omega

lemma origin_inj (N : ℕ) :
    Function.Injective (fun a : Fin N × Fin (r+1) => origin M a.1.val a.2.val) := by
  rintro ⟨i,d⟩ ⟨j,e⟩ he
  change origin M i.val d.val = origin M j.val e.val at he
  have h (i j : Fin N) (d e : Fin (r+1)) (h : i < j) :
      origin M i.val d.val < origin M j.val e.val :=
    (W.start i.val d).trans_le ((Nat.mul_le_mul_right M (show i.val+1 ≤ j.val from h)).trans
      (Nat.le_add_right _ e.val))
  have hij : i = j := le_antisymm (le_of_not_gt (fun hh => (h _ _ e d hh).ne he.symm))
    (le_of_not_gt fun hh => (h _ _ d e hh).ne he)
  subst j
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))

def cut (d : Fin (r+1)) : Cut A β n M d.val := (cut_exists A β (W.fits d)).some

variable (x : Fin N → Word α M)

def times (i : Fin N) (d : Fin (r+1)) :=
  ((Ico M J).filter (fun j => S.occ j ((W.cut d).read (x i)))).image
    (fun j => origin M i.val d.val+j)
def allTimes (v : Fin N → Fin (r+1)) := cover (W.times x) v
def pass (s : Finset ℕ) (i : Fin N) (w : Word α M) :=
  ∃ d : Fin (r+1), S.thin n M J s (origin M i.val d.val) ∧
    S.allowed M J s (origin M i.val d.val) ((W.cut d).read w)

lemma times_iff (i : Fin N) (d : Fin (r+1)) (t : ℕ) :
    t ∈ W.times x i d ↔
    ∃ j ∈ Ico M J, S.occ j ((W.cut d).read (x i)) ∧ origin M i.val d.val+j = t := by
  simp only [times,mem_image,mem_filter,and_assoc]

lemma span (v : Fin N → Fin (r+1)) : W.allTimes x v ⊆ range (N*M+J) := by
  intro t ht
  obtain ⟨i,hi⟩ := (mem_cover _).mp ht
  obtain ⟨j,hj,_,rfl⟩ := (W.times_iff x i (v i) t).mp hi
  have he := (W.start i.val (v i)).trans_le (Nat.mul_le_mul_right M i.isLt)
  exact mem_range.mpr (Nat.add_lt_add he (mem_Ico.mp hj).2)

lemma outside (i : Fin N) (d : Fin (r+1)) (s : Finset ℕ) :
    ((W.times x i d \ s).card:ℝ) = ∑ j ∈ Ico M J,
        flag (S.occ j ((W.cut d).read (x i)) ∧ origin M i.val d.val+j ∉ s) := by
  let k := origin M i.val d.val
  let T := (Ico M J).filter fun j => S.occ j ((W.cut d).read (x i)) ∧ k+j ∉ s
  have he : W.times x i d \ s = T.image (fun j => k+j) := by
    ext t
    rw [mem_sdiff,W.times_iff,mem_image]
    constructor
    · rintro ⟨⟨j,hj,ha,rfl⟩,hs⟩
      exact ⟨j,mem_filter.mpr ⟨hj,ha,hs⟩,rfl⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨hj,ha,hs⟩ := mem_filter.mp hj
    exact ⟨⟨j,hj,ha,rfl⟩,hs⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),sum_flags]

end Window
end
end Astra.Free
