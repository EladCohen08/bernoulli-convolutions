import Renyi.SqFejer

/-! # Comparing flat and triangular weights on a lattice interval -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def spanSize (R : ℝ) := ⌊R⌋₊ + 1

variable {R : ℝ}

lemma span_pos (R : ℝ) : 0 < spanSize R := Nat.succ_pos _
lemma span_ge (R : ℝ) : R ≤ spanSize R := by
  simpa [spanSize] using (Nat.lt_floor_add_one R).le
lemma span_le (hR : 1 ≤ R) : (spanSize R:ℝ) ≤ 2*R := by
  simp only [spanSize,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ R by linarith)]
lemma span_member (hR : 1 ≤ R) (i : ℕ) (hi : i ∈ range (spanSize R)) :
    (i:ℝ) ≤ R := le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
    (Nat.floor_le (by linarith))

lemma lattice_under (hR : 1 ≤ R) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range (spanSize R), ∑ j ∈ range (spanSize R), f (i-j)) ≤
      (spanSize R:ℝ) * ∑ i ∈ frame R, f i := by
  let s := range (spanSize R)
  have he (i : ℕ) (hi : i ∈ s) : ∑ j ∈ s, f ((i:ℤ)-j) ≤ ∑ j ∈ frame R, f j := by
    let c := fun j : ℕ => (i:ℤ)-j
    have hc : Set.InjOn c s := fun x _ y _ e => by unfold c at e; omega
    have hh : s.image c ⊆ frame R := by
      intro j hj
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
      rw [frame_mem]
      unfold c
      push_cast
      rw [abs_le]
      constructor <;> linarith [span_member hR i hi,span_member hR j hj',
        Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    rw [← sum_image hc]
    exact sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => hf i)
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show s.card = spanSize R from card_range _]

lemma lattice_over (hR : 1 ≤ R) (z : ℝ) (s : Finset ℤ)
    (hs : ∀ i ∈ s, |(i:ℝ)-z| ≤ 12*R) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spanSize R:ℝ) * ∑ i ∈ s, f i ≤
    ∑ i ∈ range (32*spanSize R), ∑ j ∈ range (32*spanSize R), f (⌊z⌋+(i-j)) := by
  let m := spanSize R
  let v := range (32*m)
  let u := Ico (14*m) (15*m)
  have e (i : ℕ) (hi : i ∈ u) :
      (∑ j ∈ s, f j) ≤ ∑ j ∈ v, f (⌊z⌋+((i:ℤ)-j)) := by
    let g := fun j : ℤ => (⌊z⌋+(i-j)).toNat
    have hi1 := mem_Ico.mp hi
    have ht (j : ℤ) (hj : j ∈ s) : 0 ≤ ⌊z⌋+((i:ℤ)-j) ∧ ⌊z⌋+((i:ℤ)-j) < ↑(32*m) := by
      have h1 : |j-⌊z⌋| ≤ (13:ℤ)*m := by
        have h2 : |(j:ℝ)-(⌊z⌋:ℝ)| ≤ 13*(m:ℝ) := by
          have h3 : R ≤ (m:ℝ) := span_ge R
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hs j hj)).1,(abs_le.mp (hs j hj)).2,
            Int.floor_le z,Int.lt_floor_add_one z]
        exact_mod_cast h2
      rw [abs_le] at h1
      omega
    have hg : s.image g ⊆ v := by
      intro j hj
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
      apply mem_range.mpr
      have := ht j hj'
      unfold g
      omega
    have hinj : Set.InjOn g s := by
      intro j hj k hk e
      have h1 := ht j hj
      have h2 := ht k hk
      unfold g at e
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => f (⌊z⌋+((i:ℤ)-j)))
      hg (fun _ _ _ => hf _))
    rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun j hj => by
      have := ht j hj
      congr 1; unfold g; omega)
  have hu : u ⊆ v := fun i hi => mem_range.mpr (by have := mem_Ico.mp hi; omega)
  have huc : u.card = m := by unfold u; rw [Nat.card_Ico]; omega
  have hh := sum_le_sum e
  rw [sum_const,huc,nsmul_eq_mul] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg hu
    (fun _ _ _ => sum_nonneg (fun _ _ => hf _)))

end
end Astra.Square
