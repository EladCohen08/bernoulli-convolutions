import Renyi.WLimit
import Renyi.WCompact
import Renyi.WLower

/-! # Strict entropy loss under weak separation -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open Polynomial
variable {α : Type} [Fintype α] {A : Alphabet α} {β C ρ : ℝ} {Q : ℕ} {F : ℤ[X]}

lemma outer_bound (hβ : Fourier.AlgBase β F) (hq : Period β Q) (hc : 0 < C)
    (hw : Windows β (spec A β Q) C) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset ℤ,
      (∀ i ∈ s, β^n < |(i:ℝ)| ∧ |(i:ℝ)| ≤ R*β^n) → ∑ i ∈ s, spec A β Q n i ≤ 2 := by
  have hb := hβ.one_lt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt R hb
  obtain ⟨U,δ,hd,hs,hu⟩ := omit_zeros hβ hq hc hw R m
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (tight A hw hb hq hd)
  filter_upwards [hs,ht] with n hn ht' s hi
  let p (i : ℤ) := β⁻¹^n*(i:ℝ) ∈ U
  rw [← sum_filter_add_sum_filter_not s p, show (2:ℝ) = 1+1 by norm_num]
  apply add_le_add (hn _ fun i hi => (mem_filter.mp hi).2)
  apply le_of_mul_le_mul_left _ hd
  rw [mul_one,mul_sum]
  refine le_trans (sum_le_sum (g := fun i : ℤ => spec A β Q (n+m) i) ?_) (ht' _ _ ?_)
  · intro i h
    obtain ⟨h',h''⟩ := mem_filter.mp h
    have hx : |β⁻¹^n*(i:ℝ)| ≤ R := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^n),inv_pow,inv_mul_le_iff₀ (by positivity),
        mul_comm]
      exact (hi i h').2
    rw [spec_join,mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hu _ hx h'') (spec_nn ..)
  intro i h
  obtain ⟨h1,h2⟩ := hi i (mem_filter.mp h).1
  rw [pow_add,mul_comm]
  exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right hm.le (by positivity))⟩

theorem entropy_drop (hg : Gap A β ρ) (hr : 0 < ρ) (hβ : Fourier.AlgBase β F) :
    Many.rate A β⁻¹ < log β := by
  by_contra! hh
  have hb := hβ.one_lt
  obtain ⟨K,hK,hcount⟩ := hg.count hb hr
  have hs : Size A β K := ⟨hb,hK,hcount,hh⟩
  obtain ⟨Q,hq⟩ := period_exists hb
  obtain ⟨C,hc,hw⟩ := upper hs hg hr hq
  let R := 2*K*(C+2)+1
  have hr' : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  obtain ⟨n,hn⟩ := (outer_bound hβ hq hc hw R).exists
  have hl := lower hs Q n hr'
  let s := frame (R*β^n)
  let p (i : ℤ) := |(i:ℝ)| ≤ β^n
  have hh1 := hw n 0 (s.filter p)
    (fun i hi => by rw [sub_zero];exact (mem_filter.mp hi).2)
  have hh2 := hn (s.filter fun i => ¬p i) (fun i hi => ⟨lt_of_not_ge (mem_filter.mp hi).2,
    frame_mem.mp (mem_filter.mp hi).1⟩)
  have he := add_le_add hh1 hh2
  rw [sum_filter_add_sum_filter_not] at he
  have hle := hl.trans (mul_le_mul_of_nonneg_left he (by positivity))
  unfold R at hle
  linarith

end
end Astra.Spacing
#print axioms Astra.Spacing.entropy_drop
