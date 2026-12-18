import Renyi.FiBeta

/-! # A sharp information budget for the uniform alphabet -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)
variable {α : Type} [Fintype α] (A : Alphabet α) {l q : ℝ} {n : ℕ}

lemma uniform_word (x : Word α n) :
    -log ((wordLaw (escort A 0) n).w x) = log (Fintype.card α) * n := by
  change -log (∏ i, (escort A 0).p (x i)) = _
  simp [escort,normalizer,log_pow,log_inv,mul_comm]

lemma uniform_block_cost (hq : 0 ≤ q) (n : ℕ) :
    log (en (wordLaw (escort A 0) n) (val (escort A 0) n l) 0) - q * (log (Fintype.card α) * n) ≤ log (en (wordLaw (escort A 0) n) (val (escort A 0) n l) q) := by
  let B := log (Fintype.card α) * n
  have he : exp (-(q*B)) * en (wordLaw (escort A 0) n) (val (escort A 0) n l) 0 ≤ en (wordLaw (escort A 0) n) (val (escort A 0) n l) q := by
    rw [Low.en_full (Free.full_word (escort A 0) n),Low.en_full (Free.full_word (escort A 0) n),← Law.mul]
    apply Law.mono
    intro x
    have hp := Law.cell_pos _ (Free.full_word (escort A 0) n) (val (escort A 0) n l) x
    have hh := log_le_log (Free.full_word (escort A 0) n x) (Low.weight_le_cell _ (val (escort A 0) n l) x)
    have hs : -B ≤ log ((wordLaw (escort A 0) n).cell (val (escort A 0) n l) x) := by
      unfold B
      linarith only [uniform_word A x,hh]
    rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs hq])
  have hp := en_pos (wordLaw (escort A 0) n) (val (escort A 0) n l) 0
  have hh := log_le_log (mul_pos (exp_pos _) hp) he
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,add_comm,← sub_eq_add_neg] at hh
  exact hh


lemma uniform_loss (l : ℝ) (hq : 0 ≤ q) :
    Low.rates (escort A 0) l 0 - q * log (Fintype.card α) ≤ freeEnergy (escort A 0) l q := by
  have he : Low.rates (escort A 0) l 0 = freeEnergy (escort A 0) l 0 := by simp [freeEnergy]
  rw [he]
  apply le_of_tendsto_of_tendsto
    ((freeBlock_limit (escort A 0) l 0 le_rfl).sub_const (q * log (Fintype.card α)))
    (freeBlock_limit (escort A 0) l q hq)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := div_le_div_of_nonneg_right (uniform_block_cost A (l := l) hq n)
    (by positivity : 0 ≤ (n:ℝ))
  rw [sub_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
  exact h

end
end Astra.Fibres
