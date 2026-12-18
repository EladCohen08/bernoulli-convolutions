import Astra.Indicial

/-! # Geometric intervals and the starts of groups

When each interval (L,e+bL] contains a term, a bound on the number
of group starts implies a bound on the length of the approximation.
-/
open Finset
namespace Astra.Sparse

private lemma backtrack (T : Finset ℕ) (D n : ℕ) (r : ℕ) (hr : r ∈ T)
    (hn : r + 2*D < n) :
    ∃ s ∈ starts T n D, s ≤ r ∧ r ≤ s + (T.filter (· < r)).card * D := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : ∀ j ∈ T, j < r → j+D < r
    · exact ⟨r,mem_filter.mpr ⟨hr,hn,h⟩,le_rfl,Nat.le_add_right _ _⟩
    push Not at h
    obtain ⟨j,hj,hjr,hj'⟩ := h
    obtain ⟨s,hs,hsj,hs'⟩ := ih j hjr hj (by omega)
    have ht : T.filter (· < j) ⊂ T.filter (· < r) := by
      have hsub : T.filter (· < j) ⊆ T.filter (· < r) := fun _ hh =>
        mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.trans hjr⟩
      exact (ssubset_iff_of_subset hsub).mpr ⟨j,mem_filter.mpr ⟨hj,hjr⟩,by simp⟩
    have hmul := Nat.mul_le_mul_right D (show (T.filter (· < j)).card + 1 ≤
        (T.filter (· < r)).card from card_lt_card ht)
    rw [Nat.succ_mul] at hmul
    exact ⟨s,hs,hsj.trans hjr.le,by omega⟩

theorem stretch (T : Finset ℕ) (D e n b W : ℕ)
    (hd : D ≤ W) (he : e ≤ W) (hT : T.card * D ≤ W)
    (hs : (starts T n D).card ≤ b)
    (hg : ∀ L : ℕ, e + b*L < n → ∃ j ∈ T, L < j ∧ j ≤ e+b*L) :
    n ≤ ((2*b+2)^(b+1)+2)*W := by
  by_contra! hn
  let x := fun i : ℕ => (2*b+2)^i * W
  have hm : Monotone x := fun i j hij => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0 < 2*b+2) hij)
  have hx : ∀ i ≤ b, ∃ s ∈ starts T n D, x i < s ∧ s ≤ x (i+1) := by
    intro i hi
    have hi0 : W ≤ x i := by simpa [x] using hm (Nat.zero_le i)
    have hmax : x (i+1) + 2*D < n := by
      have : x (i+1) ≤ x (b+1) := hm (Nat.succ_le_succ hi)
      rw [add_mul] at hn
      change x (b+1) + 2*W < n at hn
      omega
    have hstep : e + b * (x i + T.card * D) ≤ x (i+1) := by
      have hmul := Nat.mul_le_mul_left b (hT.trans hi0)
      have hxe : x (i+1) = (2*b+2)*x i := by unfold x; ring
      rw [hxe]
      nlinarith
    obtain ⟨j,hj,hj1,hj2⟩ := hg (x i + T.card * D) (by omega)
    obtain ⟨s,hs',hsj,hj3⟩ := backtrack T D n j hj (by omega)
    have := Nat.mul_le_mul_right D (card_filter_le T (· < j))
    exact ⟨s,hs',by omega,by omega⟩
  choose f hf using fun i : Fin (b+1) => hx i (by omega)
  have hmon : StrictMono f := by
    intro i j hij
    exact ((hf i).2.2.trans (hm (show i.val+1 ≤ j.val from hij))).trans_lt (hf j).2.1
  have hcard := card_le_card_of_injOn f (s := univ) (t := starts T n D)
    (fun i _ => (hf i).1) hmon.injective.injOn
  rw [card_univ,Fintype.card_fin] at hcard
  omega

end Astra.Sparse
#print axioms Astra.Sparse.stretch
