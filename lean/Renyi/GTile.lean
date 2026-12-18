import Renyi.GGrid
import Renyi.SqPairs

/-! # A frequency reserve for arbitrary real alphabets -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {α : Type} [Fintype α] {K : ℕ} {l B : ℝ}

/-- Use a separated integer alphabet to spread out a fixed number of copies.
Only the presence of the two endpoints is used for the original alphabet. -/
theorem Distinct.peaks (hs : Distinct K l) (hB : 0 < B) (hK : B < K)
    (A : Many.Alphabet α) :
    ∃ (δ : ℝ) (r : ℕ) (C : ℝ), 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, exp (C*n) ≤ T →
        Peak (wordLaw A n) (digit T (Many.val A n l)) (2^r)
          (exp (-(log B+2*δ)*n)) := by
  obtain ⟨C,hC⟩ := hs
  obtain ⟨δ,r,hd,hp⟩ := repeated hB hK (single A) A.pos A.d ⟨_,A.zero⟩ ⟨_,A.one⟩
  refine ⟨δ,r,C+1,hd,?_⟩
  filter_upwards [eventually_slope zero_lt_one (log (2*((2^r:ℕ):ℝ)))] with n hn T hT
  have ht := (exp_pos _).trans_le hT
  rw [mul_comm (-(log B+2*δ)),exp_nat_mul]
  refine column_peak (single A) A.d hp (exp_pos _).le ht ?_
  intro x y h
  refine lt_of_lt_of_le ?_ (mul_le_mul hT (hC n x y h) (exp_pos _).le ht.le)
  rw [← exp_add,← log_lt_iff_lt_exp (by positivity)]
  linarith

end
end Astra.Resolution
