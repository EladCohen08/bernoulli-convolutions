import Renyi.DYoung

/-! # Permutation of low digits and the carry identity -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {x y : ℤ} {m n : ℕ}

lemma coprime (n m : ℕ) : IsCoprime ((2:ℤ)^n) (3^m) := by
  have h : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  exact h.pow_left.pow_right

lemma cancel_three : low n (3^m*x) = low n (3^m*y) ↔ low n x = low n y := by
  refine ⟨fun h => low_iff.mpr ((coprime n m).dvd_of_dvd_mul_left ?_),fun h => low_mul h _⟩
  rw [mul_sub]
  exact low_iff.mp h

lemma reindex (m n : ℕ) (c : ℤ) {F : ℤ → ℝ} (hf : ∀ z, 0 ≤ F z)
    (hp : ∀ z, F (low m z) = F z) :
    ∑ i ∈ bits m, F (3^n*i-c) ≤ ∑ i ∈ bits m, F i := by
  let g := fun i : ℤ => low m (3^n*i-c)
  have hg : Set.InjOn g (bits m) := by
    intro i hi j hj he
    have ht : low m (3^n*i) = low m (3^n*j) := by
      rw [low_iff]
      simpa only [sub_sub_sub_cancel_right] using low_iff.mp he
    simpa only [low_eq hi,low_eq hj] using cancel_three.mp ht
  have hh : (bits m).image g ⊆ bits m := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact low_mem ..
  have h := sum_le_sum_of_subset_of_nonneg (f := F) hh (fun _ _ _ => hf _)
  rw [sum_image hg] at h
  simpa only [g,hp] using h

def carry (n : ℕ) (r v : ℤ) := tail n (v-3^n*r)

lemma carry_eq {v r : ℤ} (he : low n v = low n (3^n*r)) :
    v = 3^n*r + 2^n*carry n r v := by
  have hh := split_int n (v-3^n*r)
  rw [join,show low n (v-3^n*r) = 0 from Int.emod_eq_zero_of_dvd (low_iff.mp he.symm),
    zero_add] at hh
  unfold carry
  linarith

lemma concat_low (n m : ℕ) (v w r s : ℤ) :
    low (n+m) (3^m*v + 2^n*w) = low (n+m) (3^(n+m)*join n r s) ↔
      low n v = low n (3^n*r) ∧ low m w = low m (3^m*(3^n*s-carry n r v)) := by
  have hh : 3^(n+m)*join n r s = 3^m*(3^n*r) + (2:ℤ)^n*(3^m*(3^n*s)) := by
    rw [join,pow_add]; ring
  rw [hh]
  have hd {x z : ℤ} : low n (x+2^n*z) = low n x := by
    rw [low_iff,show x - (x+2^n*z) = 2^n*(-z) by ring]
    exact dvd_mul_right ..
  have hp : low (n+m) (3^m*v + 2^n*w) = low (n+m) (3^m*(3^n*r)+2^n*(3^m*(3^n*s))) →
      low n v = low n (3^n*r) := by
    intro e
    have h := low_of (Nat.le_add_right n m) e
    rwa [hd,hd,cancel_three] at h
  by_cases e : low n v = low n (3^n*r)
  · rw [and_iff_right e,low_iff,low_iff,pow_add]
    have h : 3^m*(3^n*r)+2^n*(3^m*(3^n*s)) - (3^m*v+2^n*w) =
        2^n*(3^m*(3^n*s-carry n r v)-w) := by
      linear_combination -(3:ℤ)^m * (carry_eq e)
    rw [h,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^n ≠ 0)]
  exact iff_of_false (fun h => e (hp h)) (fun h => e h.1)

end
end Astra.Dyad
