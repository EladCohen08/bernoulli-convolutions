import Astra.IntegerGrid

/-! # Comparing two grid origins at a given level

The expected ratio of the two cell probabilities is at most two, in
either direction. This gives the squared logarithm estimate directly.
-/
open Finset Real
namespace Astra.Information
noncomputable section
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

private theorem unit_cell (hw : ∀ x, 0 < w x) (c : Ω → ℤ) (z : ℤ) :
    ∑ x, (if c x = z then w x / mass w c x else 0) ≤ 1 := by
  by_cases h : ∃ y, c y = z
  · obtain ⟨y,rfl⟩ := h
    have he (x : Ω) : (if c x = c y then w x / mass w c x else 0) =
        (if c x = c y then w x else 0) / mass w c y := by
      by_cases h : c x = c y <;> simp [h, mass]
      congr! 2 with z
      split <;> simp_all
    simp_rw [he]
    rw [← sum_div]
    apply (div_le_one (mass_pos hw c y)).mpr
    unfold mass
    exact sum_le_sum fun z _ => by split_ifs <;> exact le_rfl
  push Not at h
  simp [h]

private theorem ratio_two (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (a b : Ω → ℤ)
    (d : ℤ) (h : ∀ x, a x = b x + d ∨ a x = b x + d + 1) :
    ∑ x, w x * (mass w b x / mass w a x) ≤ 2 := by
  have split (x : Ω) : w x * (mass w b x / mass w a x) =
      ∑ y, w y * (if b x = b y then w x / mass w a x else 0) := by
    unfold mass
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : b x = b y
    · rw [ite_eq_left he, ite_eq_left he.symm]; ring
    rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
    simp
  simp_rw [split]
  rw [sum_comm]
  have H (y : Ω) : (∑ x, if b x = b y then w x / mass w a x else 0) ≤ 2 := by
    have h' := add_le_add (unit_cell hw a (b y + d)) (unit_cell hw a (b y + d + 1))
    rw [← sum_add_distrib, one_add_one_eq_two] at h'
    refine le_trans (sum_le_sum ?_) h'
    intro x _
    have := h x
    have hw' := div_pos (hw x) (mass_pos hw a x)
    split_ifs <;> first | linarith | omega
  simp_rw [← mul_sum]
  have h' := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (H y) (hw y).le
  rwa [← sum_mul, hs, one_mul] at h'

private theorem log_square_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log x - log y) ^ 2 ≤ 2 * (x / y + y / x) := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
      (log x - log y) ^ 2 ≤ 2 * (x / y + y / x) := by
    have he := quadratic_le_exp_of_nonneg (sub_nonneg.mpr (log_le_log hy h))
    rw [exp_sub, exp_log hx, exp_log hy] at he
    linarith [log_le_log hy h, div_pos hy hx]
  rcases le_total y x with h | h
  · exact aux hx hy h
  rw [sub_sq_comm, add_comm]
  exact aux hy hx h

theorem overlap_cost (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (a b : Ω → ℤ)
    (d : ℤ) (h : ∀ x, a x = b x + d ∨ a x = b x + d + 1) :
    ∑ x, w x * (log (mass w a x) - log (mass w b x)) ^ 2 ≤ 8 := by
  have h1 := ratio_two hw hs a b d h
  have h2 := ratio_two hw hs b a (-d-1) (fun x => by have := h x; omega)
  have h3 := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (log_square_le (mass_pos hw a x) (mass_pos hw b x)) (hw x).le)
  refine h3.trans ?_
  simp_rw [mul_left_comm (w _) 2, mul_add (w _), ← mul_sum, sum_add_distrib]
  linarith

theorem offset_cost (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (X : Ω → ℤ)
    (D q : ℕ) [NeZero D] (u : ℤ) :
    ∑ x, w x * (log (mass w (fun y => cell D q (X y) u) x) -
      log (mass w (fun y => cell D q (X y) 0) x)) ^ 2 ≤ 8 := by
  apply overlap_cost hw hs _ _ ((q : ℤ) * u / D)
  intro x
  have hD : 0 < (D : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  simp only [cell, add_zero, mul_add, Int.add_ediv hD.ne', Int.sign_eq_one_of_pos hD]
  split <;> simp

end
end Astra.Information
#print axioms Astra.Information.offset_cost
