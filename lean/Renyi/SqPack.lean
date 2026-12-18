import Mathlib.Tactic

/-!
# Disjoint windows in a family of nested rare events

An event at j has a horizon B^(4s), where s is its severity. A later
event starting in this horizon is required to have at most one fourth
its severity. We reserve alternate geometric bins in the far half of
the exponents. Each discarded bin can be charged to a distinct event.
-/
open Finset
namespace Astra.Square
noncomputable section
open scoped Classical

def rad (B s : ℕ) := B^(4*s)
def slots (s : ℕ) := Ico s (2*s)
def bin (B j l : ℕ) := Ico (j + B^(2*l)) (j + B^(2*l+1))

def Hit (B : ℕ) (s : ℕ → ℕ) (j i : ℕ) := j < i ∧ i ≤ j + rad B (s j)

def Parent (B : ℕ) (s : ℕ → ℕ) (J : Finset ℕ) (j i : ℕ) :=
  j ∈ J ∧ Hit B s j i ∧ ∀ k ∈ J, Hit B s k i → k ≤ j

def Clear (B : ℕ) (s : ℕ → ℕ) (J : Finset ℕ) (j l : ℕ) : Prop :=
  ∀ i ∈ J, j < i → ∀ t ∈ bin B j l, i ≤ t → i + rad B (s i) < t

def usable (B : ℕ) (s : ℕ → ℕ) (J : Finset ℕ) (j : ℕ) :=
  (slots (s j)).filter (Clear B s J j)

def kept (B : ℕ) (s : ℕ → ℕ) (J : Finset ℕ) (j : ℕ) :=
  (usable B s J j).biUnion (bin B j)

variable {B : ℕ} {s : ℕ → ℕ} {J : Finset ℕ} {i j l r t : ℕ}

lemma bin_mem (h : t ∈ bin B j l) : j+B^(2*l) ≤ t ∧ t < j+B^(2*l+1) :=
  mem_Ico.mp h

lemma bin_inside (hb : 4 ≤ B) (hr : l ∈ slots r) (ht : t ∈ bin B j l) :
    j < t ∧ t ≤ j + rad B r := by
  obtain ⟨_,hh⟩ := mem_Ico.mp hr
  obtain ⟨ht,ht'⟩ := bin_mem ht
  unfold rad
  have h := Nat.pow_le_pow_right (show 0 < B by omega) (show 2*l+1 ≤ 4*r by omega)
  have hp := Nat.pow_pos (show 0 < B by omega) (n := 2*l)
  omega

lemma bin_gap (hb : 4 ≤ B) (hl : l < r) :
    4 * B^(2*l+1) ≤ B^(2*r) := by
  calc
    _ ≤ B * B^(2*l+1) := Nat.mul_le_mul_right _ hb
    _ = B^(2*l+1+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma bins_disjoint (hb : 4 ≤ B) (j : ℕ) :
    Pairwise (Function.onFun Disjoint (bin B j)) := by
  intro l r h
  simp only [Function.onFun,disjoint_left]
  intro t ht ht'
  obtain ⟨_,h1⟩ := bin_mem ht
  obtain ⟨_,h2⟩ := bin_mem ht'
  have h3 := (bin_mem ht).1
  have h4 := (bin_mem ht').1
  rcases lt_or_gt_of_ne h with h|h
  · have := bin_gap hb h
    omega
  · have := bin_gap hb h
    omega

lemma kept_mem (ht : t ∈ kept B s J j) :
    ∃ l ∈ slots (s j), Clear B s J j l ∧ t ∈ bin B j l := by
  obtain ⟨l,hl,ht⟩ := mem_biUnion.mp ht
  exact ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,ht⟩

lemma kept_disjoint (hb : 4 ≤ B) (s : ℕ → ℕ) (J : Finset ℕ) :
    (↑J : Set ℕ).PairwiseDisjoint (kept B s J) := by
  intro j hj i hi h
  apply disjoint_left.mpr
  intro t hjt hit
  obtain ⟨l,hl,hcl,hlt⟩ := kept_mem hjt
  obtain ⟨r,hr,hcr,hrt⟩ := kept_mem hit
  have h1 := bin_inside hb hl hlt
  have h2 := bin_inside hb hr hrt
  rcases lt_or_gt_of_ne h with h|h
  · exact (hcl i hi h t hlt h2.1.le).not_ge h2.2
  · exact (hcr j hj h t hrt h1.1.le).not_ge h1.2

structure Proper (B : ℕ) (s : ℕ → ℕ) (J : Finset ℕ) : Prop where
  base : 4 ≤ B
  high : ∀ j ∈ J, 2 ≤ s j
  nested : ∀ j ∈ J, ∀ i ∈ J, Hit B s j i → 4 * s i ≤ s j

namespace Proper
variable (h : Proper B s J)
include h

lemma small (hj : j ∈ J) (hi : i ∈ J) (hji : Hit B s j i) :
    rad B (s i) ≤ B^(s j) ∧ 2 * rad B (s i) ≤ rad B (s j) := by
  have hb := h.base
  have hs := h.high j hj
  have ht := Nat.pow_le_pow_right (show 0 < B by omega) (h.nested j hj i hi hji)
  refine ⟨ht,?_⟩
  calc
    _ ≤ B * B^(s j) := Nat.mul_le_mul (by omega) ht
    _ = B^(s j+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (show s j + 1 ≤ 4*s j by omega)

/-- Every later event in the horizon has a direct child just to its left. -/
lemma child (hj : j ∈ J) (hi : i ∈ J) (hji : Hit B s j i) :
    ∃ k ∈ J, Parent B s J j k ∧ k ≤ i ∧ i + 2 * rad B (s i) ≤ k + 2 * B^(s j) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hh : ∀ k ∈ J, Hit B s k i → k ≤ j
    · exact ⟨i,hi,⟨hj,hji,hh⟩,le_rfl,Nat.add_le_add_left (Nat.mul_le_mul_left 2
        (h.small hj hi hji).1) _⟩
    push Not at hh
    obtain ⟨k,hk,hki,hjk⟩ := hh
    obtain ⟨l,hl,hl',hlk,hlk'⟩ := ih k hki.1 hk ⟨hjk,hki.1.le.trans hji.2⟩
    have h1 := (h.small hk hi hki).2
    have h2 := hki.2
    exact ⟨l,hl,hl',hlk.trans hki.1.le,by omega⟩

lemma charge (hj : j ∈ J) (hl : l ∈ slots (s j)) (hc : ¬ Clear B s J j l) :
    ∃ k ∈ J, Parent B s J j k ∧ j+B^(2*l) ≤ k+2*B^(s j) ∧ k < j+B^(2*l+1) := by
  unfold Clear at hc
  push Not at hc
  obtain ⟨i,hi,hji,t,ht,hit,hit'⟩ := hc
  obtain ⟨k,hk,hpar,hki,hki'⟩ := h.child hj hi ⟨hji,hit.trans (bin_inside h.base hl ht).2⟩
  have := bin_mem ht
  exact ⟨k,hk,hpar,by omega,by omega⟩

lemma capacity (hj : j ∈ J) :
    s j ≤ (usable B s J j).card + (J.filter (Parent B s J j)).card := by
  let U := (slots (s j)).filter fun l => ¬ Clear B s J j l
  have hh : ∀ l ∈ U, ∃ k ∈ J, Parent B s J j k ∧
      j+B^(2*l) ≤ k+2*B^(s j) ∧ k < j+B^(2*l+1) := fun l hl =>
    h.charge hj (mem_filter.mp hl).1 (mem_filter.mp hl).2
  choose! f hf hf' using hh
  have hinj : U.card ≤ (J.filter (Parent B s J j)).card := by
    apply card_le_card_of_injOn f (fun l hl => mem_filter.mpr ⟨hf l hl,(hf' l hl).1⟩)
    have hlt (l r : ℕ) (hl : l ∈ U) (hr : r ∈ U) (hlr : l < r) : f l < f r := by
      have hl' := (mem_Ico.mp (mem_filter.mp hl).1).1
      have h1 := (hf' l hl).2.2
      have h2 := (hf' r hr).2.1
      have hb := h.base
      have h3 := bin_gap hb hlr
      have h4 := Nat.pow_le_pow_right (show 0 < B by omega) (show s j ≤ 2*l+1 by omega)
      omega
    intro l hl r hr he
    exact le_antisymm (le_of_not_gt fun h => (hlt r l hr hl h).ne he.symm)
      (le_of_not_gt fun h => (hlt l r hl hr h).ne he)
  have htc := card_filter_add_card_filter_not (s := slots (s j)) (Clear B s J j)
  have hslot : (slots (s j)).card = s j := by simp [slots]; omega
  unfold usable
  unfold U at hinj
  omega

theorem pack :
    (∑ j ∈ J, s j) ≤ 2 * ∑ j ∈ J, (usable B s J j).card := by
  have hh := sum_le_sum (s := J) fun j hj => h.capacity hj
  rw [sum_add_distrib] at hh
  have hu : (∑ j ∈ J, (J.filter (Parent B s J j)).card) ≤ J.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)
    intro j _ i _ hne
    apply disjoint_left.mpr
    intro k hk hk'
    have h1 := (mem_filter.mp hk).2
    have h2 := (mem_filter.mp hk').2
    exact hne (le_antisymm (h2.2.2 j h1.1 h1.2.1) (h1.2.2 i h2.1 h2.2.1))
  have hl : 2 * J.card ≤ ∑ j ∈ J, s j := by
    simpa [mul_comm] using sum_le_sum (s := J) h.high
  omega

end Proper
end
end Astra.Square
#print axioms Astra.Square.Proper.pack
