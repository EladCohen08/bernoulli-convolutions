import Astra.WindowChoice

/-! # Entropy surplus across a finite block

Bound the information in the initial cell by the logarithm of a
covering number. At an injective terminal resolution the information
is exactly the sum of the individual letter entropies.
-/
open Finset Real
namespace Astra.Information
noncomputable section
open scoped Classical

variable {Ω B : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma reciprocal_mass (hw : ∀ x, 0 < w x) (c : Ω → B) (S : Finset B)
    (hc : ∀ x, c x ∈ S) : ∑ x, w x / mass w c x ≤ (S.card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (fun x _ => hc x)]
  calc
    _ ≤ ∑ _b ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      by_cases h : ∃ y, c y = b
      · obtain ⟨y,rfl⟩ := h
        have he (z) (hz : z ∈ univ.filter (fun x => c x = c y)) :
            w z / mass w c z = w z / mass w c y := by
          simp only [mass, (mem_filter.mp hz).2]
        rw [sum_congr rfl he, ← sum_div, div_le_one (mass_pos hw c y)]
        simp [mass, sum_filter]
      push Not at h
      simp [h]
    _ = _ := by simp

theorem initial_entropy (hw : ∀ x, 0 < w x) (hw1 : ∑ x, w x = 1)
    (c : Ω → B) (S : Finset B) (hc : ∀ x, c x ∈ S) :
    ∑ x, w x * -log (mass w c x) ≤ log S.card := by
  obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, w x ≠ 0 by rw [hw1]; exact one_ne_zero)
  have hk : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨_,hc x⟩
  have ht (y) : w y * -log (mass w c y) ≤ w y / mass w c y / S.card +
      w y * (log S.card - 1) := by
    have hp := mass_pos hw c y
    have h := log_le_sub_one_of_pos (show 0 < (mass w c y)⁻¹ / S.card by positivity)
    rw [log_div (by positivity) hk.ne', log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h (hw y).le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hh := sum_le_sum (s := univ) fun y _ => ht y
  rw [sum_add_distrib, ← sum_div, ← sum_mul, hw1] at hh
  linarith only [hh, (div_le_one hk).mpr (reciprocal_mass hw c S hc)]

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (L : Tensor.Law ι α)

def totalEntropy := ∑ i, ∑ a, L.p i a * -log (L.p i a)

theorem terminal_entropy (hp : ∀ i a, 0 < L.p i a) (c : (ι → α) → B)
    (hc : Function.Injective c) :
    L.mean (fun x => -log (mass L.wt c x)) = totalEntropy L := by
  have hid (x : ι → α) : mass L.wt c x = L.wt x := by simp [mass, hc.eq_iff]
  have hi (x : ι → α) : -log (mass L.wt c x) = ∑ i, -log (L.p i (x i)) := by
    rw [hid, Tensor.Law.wt, log_prod (fun i _ => (hp i _).ne'), sum_neg_distrib]
  unfold Tensor.Law.mean totalEntropy
  simp_rw [hi, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change L.mean (fun x => -log (L.p i (x i))) = _
  rw [← L.mean_avg i]
  simp only [Tensor.Law.avg, Function.update_self, Tensor.Law.mean, ← sum_mul, L.mass_one, one_mul]

theorem block_entropy (hp : ∀ i a, 0 < L.p i a)
    (f : ι → α → ℝ) (t : ℕ → ℕ) (n : ℕ) (S : Finset ℤ)
    (hc : ∀ x, realCell f (t 0) x ∈ S) (hf : Function.Injective (realCell f (t n))) :
    totalEntropy L - log S.card ≤ ∑ i ∈ range n, L.mean
      (informationAt f L (t (i+1)) - informationAt f L (t i)) := by
  have he (g h : (ι → α) → ℝ) : L.mean (g - h) = L.mean g - L.mean h := by
    simp [Tensor.Law.mean, mul_sub, sum_sub_distrib]
  simp_rw [he]
  rw [sum_range_sub (fun i => L.mean (informationAt f L (t i)))]
  have hw (x : ι → α) : 0 < L.wt x := prod_pos fun _ _ => hp _ _
  exact sub_le_sub (terminal_entropy L hp _ hf).symm.le (initial_entropy hw L.mass_one _ S hc)

end
end Astra.Information
#print axioms Astra.Information.block_entropy
