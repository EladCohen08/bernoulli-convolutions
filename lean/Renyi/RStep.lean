import Renyi.RTrim

/-! # A summable increment for the supremum over all translations -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open Filter
variable {β A M U : ℝ} {k : ℝ → ℝ} {n : ℕ}

def Step (β : ℝ) (k : ℝ → ℝ) (n : ℕ) :=
  ∀ M : ℝ, 0 < M → bounded β k n M → bounded β k (n+1) (M + M/(n:ℝ)^2)

theorem step (hb : 1 < β) (h : Tidy β k A) (hk : Function.Even k)
    (ha : Align β k A) (ht : Cutoff β k A) (hd : Apart β k) :
    ∀ᶠ n in atTop, Step β k n := by
  obtain ⟨U,hU,hu⟩ := scarce hb h hk ht
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hd U hU)
  filter_upwards [hu,eventually_ge_atTop (L*L),eventually_gt_atTop 0] with n hn hn' hn0
  have he := hL (Nat.sqrt n) (Nat.le_sqrt.mpr hn')
  intro M hm hh m hmn z s hs
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with hmn'|hsmall
  · subst m
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · rw [weights,sum_empty]
      positivity
    let x : ℤ → ℝ := fun i => β⁻¹^n*(i:ℝ)
    have hv : ∀ i ∈ s, |x i - β⁻¹^n*z| ≤ 1 := fun i hi => scale_unit hb (hs i hi)
    obtain ⟨j,hj,hmin⟩ := exists_min_image s (fun i => orbit β k (Nat.sqrt n) (x i)) hs'
    let p := fun i : ℤ => 1 ≤ β * |x i - x j|
    unfold weights
    rw [← sum_filter_add_sum_filter_not _ p,add_comm]
    refine add_le_add (short_cold hb h.pos hn0 hh j ?_)
      (shift_hot hk ha hn hm hh (β⁻¹^n*z) ?_ ?_)
    · exact fun i hi => le_of_not_ge (mem_filter.mp hi).2
    · exact fun i hi => hv i (mem_filter.mp hi).1
    intro i hi
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    refine he (x i) (x j) hi'' ?_ (hmin i hi')
    have hp := abs_sub_le (x i) (β⁻¹^n*z) (x j)
    rw [abs_sub_comm (β⁻¹^n*z) (x j)] at hp
    linarith only [hp,hv i hi',hv j hj]
  exact le_add_of_le_of_nonneg (hh m hsmall z s hs) (by positivity)

end
end Astra.Translate
