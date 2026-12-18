import Astra.WindowChoice

/-! # From paired cells to actual distances on the line -/
open Finset Real
namespace Astra.Information
noncomputable section

theorem same_cell {X Y : ℝ} {t : ℕ} (h : ⌊(2:ℝ)^t * X⌋ = ⌊(2:ℝ)^t * Y⌋) :
    |X - Y| < 1 / 2^t := by
  have h1 := Int.floor_le ((2:ℝ)^t * X)
  have h2 := Int.lt_floor_add_one ((2:ℝ)^t * X)
  rw [h] at h1 h2
  rw [lt_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (2:ℝ)^t by positivity)]
  rw [← abs_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((2:ℝ)^t * Y), Int.lt_floor_add_one ((2:ℝ)^t * Y)]

theorem separated_cells {X Y : ℝ} {t : ℕ} (h : 1 < |⌊(2:ℝ)^t * X⌋ - ⌊(2:ℝ)^t * Y⌋|) :
    1 / 2^t < |X - Y| := by
  have h1 := Int.floor_le ((2:ℝ)^t * X)
  have h2 := Int.lt_floor_add_one ((2:ℝ)^t * X)
  have h3 := Int.floor_le ((2:ℝ)^t * Y)
  have h4 := Int.lt_floor_add_one ((2:ℝ)^t * Y)
  rw [div_lt_iff₀ (by positivity), ← abs_of_pos (show 0 < (2:ℝ)^t by positivity), ← abs_mul]
  rcases lt_abs.mp h with ha | ha
  · have ha' : (2:ℝ) ≤ (⌊(2:ℝ)^t * X⌋ : ℝ) - ⌊(2:ℝ)^t * Y⌋ := by
      exact_mod_cast (show (2:ℤ) ≤ ⌊(2:ℝ)^t * X⌋ - ⌊(2:ℝ)^t * Y⌋ by omega)
    exact lt_abs.mpr (Or.inl (by linarith))
  · have ha' : (2:ℝ) ≤ (⌊(2:ℝ)^t * Y⌋ : ℝ) - ⌊(2:ℝ)^t * X⌋ := by
      exact_mod_cast (show (2:ℤ) ≤ ⌊(2:ℝ)^t * Y⌋ - ⌊(2:ℝ)^t * X⌋ by omega)
    exact lt_abs.mpr (Or.inr (by linarith))

variable {Ω : Type*} {R S : Ω → Ω → Prop} {w : Ω → ℝ}

lemma Paired.mono (h : Paired R w) (hs : ∀ x y, R x y → S x y) : Paired S w := by
  induction h with
  | zero => exact .zero
  | add _ x y hxy a ha ih => exact ih.add x y (hs x y hxy) a ha

def apart (X : Ω → ℝ) (v w : ℕ) (x y : Ω) :=
  1 / 2^w < |X x - X y| ∧ |X x - X y| < 1 / 2^v

end
end Astra.Information
