import Renyi.DBranch

/-! # The uniform spectral gap of the nontrivial dyadic characters -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open scoped ComplexConjugate

variable {L k : ℕ} {x y : ℤ}

def rootOf (L : ℕ) := Complex.exp (2 * Real.pi * Complex.I / ((2^L:ℕ):ℂ))

lemma primitive (L : ℕ) : IsPrimitiveRoot (rootOf L) (2^L) :=
  Complex.isPrimitiveRoot_exp _ (by positivity)

lemma root_ne (L : ℕ) : rootOf L ≠ 0 := (primitive L).ne_zero (by positivity)

lemma root_norm (L : ℕ) : ‖rootOf L‖ = 1 := by
  rw [rootOf,Complex.norm_exp,Complex.div_re]
  simp only [Complex.ofReal_im,mul_zero,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re, Complex.natCast_im,Complex.natCast_re]
  simp

def chi (L k : ℕ) (x : ℤ) := (rootOf L)^((k:ℤ)*x)

lemma chi_norm (L k : ℕ) (x : ℤ) : ‖chi L k x‖ = 1 := by
  rw [chi,norm_zpow,root_norm,one_zpow]

lemma chi_add (L k : ℕ) (x y : ℤ) : chi L k (x+y) = chi L k x * chi L k y := by
  rw [chi,chi,chi,mul_add,zpow_add₀ (root_ne L)]

lemma chi_sub (L k : ℕ) (x y : ℤ) : chi L k (x-y) = chi L k x * conj (chi L k y) := by
  have he : chi L k y * conj (chi L k y) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chi_norm]; norm_num
  calc
    _ = chi L k (x-y) * (chi L k y * conj (chi L k y)) := by rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,← chi_add,sub_add_cancel]

lemma root_low (L : ℕ) (x : ℤ) : rootOf L ^ low L x = rootOf L ^ x := by
  have h : (2:ℤ)^L ∣ x - low L x := low_iff.mp (low_low le_rfl x)
  have h1 := ((primitive L).zpow_eq_one_iff_dvd (x-low L x)).mpr (by exact_mod_cast h)
  rw [zpow_sub₀ (root_ne L),div_eq_one_iff_eq (zpow_ne_zero _ (root_ne L))] at h1
  exact h1.symm

lemma orthogonal (L : ℕ) (x y : ℤ) :
    ∑ k ∈ range (2^L), (chi L k (x-y)).re = 2^L * flag (low L x = low L y) := by
  have he (k : ℕ) : chi L k (x-y) = (rootOf L ^ (x-y))^k := by
    rw [chi,mul_comm,zpow_mul,zpow_natCast]
  simp_rw [he]
  rw [← Complex.re_sum]
  by_cases e : low L x = low L y
  · have hh := ((primitive L).zpow_eq_one_iff_dvd (x-y)).mpr (by exact_mod_cast low_iff.mp e.symm)
    simp only [hh,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one, Complex.natCast_re,flag_true e]
    norm_cast
  have hn : rootOf L ^ (x-y) ≠ 1 := by
    intro h
    exact e (low_iff.mpr (by exact_mod_cast ((primitive L).zpow_eq_one_iff_dvd _).mp h)).symm
  have hd : (rootOf L ^ (x-y))^(2^L:ℕ) = 1 := by
    rw [← zpow_natCast,← zpow_mul,(primitive L).zpow_eq_one_iff_dvd]
    exact dvd_mul_left ..
  rw [geom_sum_eq hn,hd,sub_self,zero_div,Complex.zero_re,flag_false e,mul_zero]

lemma odd_cancel (hd : low 1 x ≠ low 1 y) (hk : 0 < k) (hb : k < 2^L) :
    low L ((k:ℤ)*(x-y)) ≠ 0 := by
  have h2 : IsCoprime (2:ℤ) (x-y) := by
    have h : (x-y)%2 = 1 := by unfold low at hd; omega
    exact ⟨-((x-y)/2),1,by omega⟩
  intro h
  have h3 : (2:ℤ)^L ∣ k := (show IsCoprime ((2:ℤ)^L) (x-y) from h2.pow_left).dvd_of_dvd_mul_right (Int.dvd_of_emod_eq_zero h)
  have hm := Int.le_of_dvd (by exact_mod_cast hk : 0 < (k:ℤ)) h3
  exact (not_le.mpr hb) (by exact_mod_cast hm)

lemma uniform_gap (L : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ k ∈ range (2^L), k ≠ 0 → ∀ x y : ℤ, low 1 x ≠ low 1 y →
      (chi L k (x-y)).re ≤ 1 - g := by
  let u := fun v : ℤ => if v = 0 then (1:ℝ) else 1 - (rootOf L ^ v).re
  obtain ⟨v,hv,hmin⟩ := exists_min_image (bits L) u ⟨_,low_mem L 0⟩
  refine ⟨u v,?_,?_⟩
  · by_cases e : v = 0
    · simp [u,e]
    have hn : rootOf L ^ v ≠ 1 := by
      intro h
      have hd : (2:ℤ)^L ∣ v := by exact_mod_cast ((primitive L).zpow_eq_one_iff_dvd _).mp h
      exact e ((low_eq hv).symm.trans (Int.emod_eq_zero_of_dvd hd))
    have hs := Complex.normSq_sub (rootOf L ^ v) 1
    have ht := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    simp only [Complex.normSq_eq_norm_sq,norm_zpow,root_norm,one_zpow,
      map_one,mul_one] at hs
    rw [show u v = _ from ite_eq_right e]
    linarith
  intro k hk h0 x y he
  have hh := hmin _ (low_mem L ((k:ℤ)*(x-y)))
  rw [show u (low L ((k:ℤ)*(x-y))) = 1 - (rootOf L ^ low L ((k:ℤ)*(x-y))).re from
    ite_eq_right (odd_cancel he (Nat.pos_of_ne_zero h0) (mem_range.mp hk)),root_low] at hh
  unfold chi
  linarith

end
end Astra.Dyad
