import Renyi.WUpper
import Renyi.WPay
import Renyi.WAnalytic

/-! # Rescaled spectral mass cannot settle on a finite set of nonzero frequencies -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open Polynomial
variable {α : Type} [Fintype α] {A : Alphabet α} {β C x ε : ℝ} {Q : ℕ} {F : ℤ[X]}

def SmallOn (A : Alphabet α) (β : ℝ) (Q : ℕ) (U : Set ℝ) (ε : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ s : Finset ℤ, (∀ i ∈ s, β⁻¹^n*(i:ℝ) ∈ U) →
    ∑ i ∈ s, spec A β Q n i ≤ ε

lemma SmallOn.union {U V : Set ℝ} {δ : ℝ} (h : SmallOn A β Q U ε)
    (h' : SmallOn A β Q V δ) : SmallOn A β Q (U ∪ V) (ε+δ) := by
  filter_upwards [h,h'] with n hn hm s hs
  rw [← sum_filter_add_sum_filter_not s (fun i : ℤ => β⁻¹^n*(i:ℝ) ∈ U)]
  exact add_le_add (hn _ fun i hi => (mem_filter.mp hi).2) (hm _ fun i hi =>
    (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)

lemma avoid (hβ : Fourier.AlgBase β F) (hq : 0 < Q) (hc : 0 < C)
    (hw : Windows β (spec A β Q) C) (hx : 1 ≤ |x|) (he : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ SmallOn A β Q U ε := by
  obtain ⟨k,hk⟩ := little A hβ hq hx (div_pos he hc)
  let U := {y : ℝ | |β^k*(y-x)| < 1} ∩ {y : ℝ | spec A β Q k (β^k*y) < ε/C}
  have ho : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt ((spec_cont A β Q k).comp (continuous_const.mul continuous_id')) continuous_const)
  have hb := hβ.α_pos
  refine ⟨U,ho,⟨by simp,hk⟩,?_⟩
  filter_upwards [eventually_ge_atTop k] with N hN s hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 (i : ℤ) : β^k*(β⁻¹^(n+k)*i) = β⁻¹^n*(i:ℝ) := by
    rw [inv_pow,inv_pow,pow_add];field_simp
  have h2 : ∑ i ∈ s, spec A β Q n i ≤ C := by
    apply hw n (β^n*(β^k*x))
    intro i hi
    have h : |β^k*(β⁻¹^(n+k)*i-x)| < 1 := (hs i hi).1
    rw [mul_sub,h1] at h
    have ht := mul_le_mul_of_nonneg_left h.le (pow_pos hb n).le
    rw [mul_one] at ht
    nth_rw 1 [← abs_of_pos (pow_pos hb n)] at ht
    rw [← abs_mul,mul_sub,
      inv_pow,mul_inv_cancel_left₀ (by positivity : β^n ≠ 0)] at ht
    exact ht
  refine le_trans (sum_le_sum (g := fun i : ℤ => spec A β Q n i * (ε/C)) ?_) ?_
  · intro i hi
    rw [spec_join,← h1]
    exact mul_le_mul_of_nonneg_left (hs i hi).2.le (spec_nn ..)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp)

end
end Astra.Spacing
