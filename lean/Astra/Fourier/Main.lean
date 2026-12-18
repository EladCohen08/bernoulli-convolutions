import Astra.Fourier.Bridge
import Astra.Fourier.Reduction

/-!
# Main results (case `M(F) > α²`, shift `η = 0`, separation `R = 1`)

* `AlgBase.arithGeneric_of_monic` : equation (1) for algebraic integers with `M > α²`;
* `AlgBase.arithGeneric_of_finite` : equation (1) for all `F` with `M > α²`, assuming the
  finite-place half `log lead F ≤ ∑_{v ∤ ∞} log⁺ |α|_v` of the height/Mahler identity;
* `fourier_product_bound` : (1) ⇒ for every large `t`, with `α^N ≤ |t|/π < α^{N+1}`,
  `‖μ̂(t)‖ ≤ cos(π/H_F)^k` for some `k ≥ c (log N)²` (application to the product).
-/

noncomputable section

open Polynomial NumberField Real MeasureTheory

namespace Astra.Fourier

namespace AlgBase

variable {α : ℝ} {F : ℤ[X]} (hB : AlgBase α F)
include hB

/-- `H_F ≥ 2`: `F(0)` and the leading coefficient are distinct nonzero integer coefficients. -/
lemma two_le_coeffSum : 2 ≤ coeffSum F := by
  have hd : F.natDegree ≠ 0 := by
    intro h
    have hr := hB.root
    rw [eq_C_of_natDegree_eq_zero h, aeval_C] at hr
    have h0 : F.coeff 0 ≠ 0 := hB.coeff_zero_ne
    rw [eq_intCast] at hr
    exact h0 (by exact_mod_cast hr)
  rw [coeffSum_eq_range]
  have h0 : (1 : ℝ) ≤ |(F.coeff 0 : ℝ)| := by
    have := hB.coeff_zero_ne
    have : (1 : ℤ) ≤ |F.coeff 0| := Int.one_le_abs this
    exact_mod_cast this
  have hl : (1 : ℝ) ≤ |(F.coeff F.natDegree : ℝ)| := by
    have : F.coeff F.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB.ne_zero
    have : (1 : ℤ) ≤ |F.coeff F.natDegree| := Int.one_le_abs this
    exact_mod_cast this
  have hsub : ({0, F.natDegree} : Finset ℕ) ⊆ Finset.range (F.natDegree + 1) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => |(F.coeff k : ℝ)|) (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_pair (Ne.symm hd)] at this
  linarith

/-- **Application to the product**: equation (1) gives `‖μ̂(t)‖ ≤ cos(π/H)^k`, `k ≥ c (log N)²`,
where `α^N ≤ |t|/π < α^{N+1}`. -/
theorem fourier_product_bound (hA : ArithGeneric α F) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ t : ℝ, π * α ^ N₀ ≤ |t| →
      ∃ N : ℕ, N₀ ≤ N ∧ α ^ N ≤ |t| / π ∧ |t| / π < α ^ (N + 1) ∧
        ∃ k : ℕ, c * log N ^ 2 ≤ k ∧
          ‖charFun (bernoulliConv α) t‖ ≤ cos (π / coeffSum F) ^ k := by
  obtain ⟨c, hc, N₀, hN₀⟩ := hA
  refine ⟨c, hc, N₀, fun t ht => ?_⟩
  have hα := hB.one_lt
  have hπ : π ≤ |t| := le_trans (le_mul_of_one_le_right pi_pos.le (one_le_pow₀ hα.le)) ht
  obtain ⟨N, ξ, hξ1, hξα, htN, h1, h2⟩ := exists_scale hα hπ
  have hNN : N₀ ≤ N := by
    by_contra h
    push Not at h
    have : α ^ (N + 1) ≤ α ^ N₀ := pow_le_pow_right₀ hα.le h
    have : |t| / π < α ^ N₀ := lt_of_lt_of_le h2 this
    rw [div_lt_iff₀ pi_pos] at this
    linarith
  obtain ⟨S, hS, -, hcard⟩ := hN₀ N hNN ξ ⟨hξ1, hξα.le⟩
  refine ⟨N, hNN, h1, h2, S.card, hcard, ?_⟩
  have hH := hB.two_le_coeffSum
  refine (norm_charFun_le_cos_pow hα hH htN).trans ?_
  obtain ⟨hlt, h0⟩ := cos_pi_div_lt_one hH
  exact pow_le_pow_of_le_one h0 hlt.le (Finset.card_le_card hS)

/-- End-to-end for algebraic integers with `M(F) > α²`. -/
theorem fourier_product_bound_monic (hM : α ^ 2 < mahler F) (hmon : F.leadingCoeff = 1) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ t : ℝ, π * α ^ N₀ ≤ |t| →
      ∃ N : ℕ, N₀ ≤ N ∧ α ^ N ≤ |t| / π ∧ |t| / π < α ^ (N + 1) ∧
        ∃ k : ℕ, c * log N ^ 2 ≤ k ∧
          ‖charFun (bernoulliConv α) t‖ ≤ cos (π / coeffSum F) ^ k :=
  hB.fourier_product_bound (hB.arithGeneric_of_monic hM hmon)

end AlgBase

end Astra.Fourier
