import Renyi.RHot
import Renyi.RAlign

/-! # Removing a high-cost part of a translated interval -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {β A M U : ℝ} {k : ℝ → ℝ} {s : Finset ℤ} {n : ℕ}

lemma shift_hot (hk : Function.Even k) (al : Align β k A) (h : Scarce β k A U n)
    (hm : 0 < M) (hh : bounded β k n M) (v : ℝ)
    (hv : ∀ i ∈ s, |β⁻¹^n * (i:ℝ) - v| ≤ 1)
    (hx : ∀ i ∈ s, U*log (Nat.sqrt n) ≤ orbit β k (Nat.sqrt n) (β⁻¹^n * (i:ℝ))) :
    weights β k n s ≤ M/(n:ℝ)^2 := by
  obtain ⟨d,h1,h2,h3⟩ := al n v
  have he : weights β k n (s.image (· + d)) = weights β k n s := by
    unfold weights
    rw [sum_image (by intro i _ j _ hij; exact add_right_cancel hij)]
    exact sum_congr rfl fun i _ => by rw [Int.cast_add,h1]
  rw [← he]
  refine hot_cost hk h hm hh (v + β⁻¹^n*d) ?_ ?_ ?_
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [Int.cast_add,mul_add,add_sub_add_right_eq_sub]
    exact hv j hj
  · intro j hj i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    rw [Int.cast_add]
    exact h3 u (hv u hu) j hj
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [Int.cast_add,h2]
  exact hx j hj

lemma short_cold (hb : 1 < β) (hk : ∀ z, 0 ≤ k z) (hn : 0 < n) (hh : bounded β k n M)
    (j : ℤ) (hs : ∀ i ∈ s, β*|β⁻¹^n*(i:ℝ) - β⁻¹^n*(j:ℝ)| ≤ 1) :
    weights β k n s ≤ M := by
  have hp : 0 < β := by linarith
  refine le_trans (b := weights β k (n-1) s)
    (sum_le_sum fun i _ => score_anti hk β i (Nat.sub_le n 1))
    (hh (n-1) (by omega) j s ?_)
  intro i hi
  have h1 := hs i hi
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^n),
    inv_pow,← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    one_mul] at h1
  rw [show β^n = β*β^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn]] at h1
  exact (mul_le_mul_iff_right₀ hp).mp h1

lemma scale_unit (hb : 1 < β) {i z : ℝ} (hi : |i-z| ≤ β^n) :
    |β⁻¹^n*i - β⁻¹^n*z| ≤ 1 := by
  have hp : 0 < β := by linarith
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^n),inv_pow,
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact hi

end
end Astra.Translate
