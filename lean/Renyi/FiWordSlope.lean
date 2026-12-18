import Renyi.FiWordLimit

/-! # Uniform control of the word sums as their order varies -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Low.rates A l 0)

variable {r : ℝ}

lemma word_slopes (hn : l ≠ 0) (hu : |l| < 1) (hx : x ∈ (law A l).support)
    (hq : q ≤ r) (h : 0 < n) :
    wordExponent A l q x n - (r-q)*Free.logBudget A ≤ wordExponent A l r x n ∧
      wordExponent A l r x n ≤ wordExponent A l q x n := by
  have h0 := word_pos A hn hu hx
  constructor
  · have ht : exp (-((r-q)*Free.logBudget A)*(n:ℝ)) * wordZ A l q n x ≤ wordZ A l r n x := by
      unfold wordZ
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      have hp := Many.positive A n w
      rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add]
      have hb : -log ((Many.letters A n).wt w) ≤ Free.logBudget A*n := Free.word_surprise A w
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)])
    have he := log_le_log (mul_pos (exp_pos _) (h0 q n)) ht
    rw [log_mul (exp_pos _).ne' (h0 q n).ne',log_exp] at he
    rw [wordExponent,wordExponent,sub_le_iff_le_add,div_le_iff₀ (by positivity : (0:ℝ) < n),
      add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith only [he]
  apply div_le_div_of_nonneg_right (log_le_log (h0 r n) ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun w _ => rpow_le_rpow_of_exponent_ge (Many.positive _ _ _) ?_ hq
  change (wordLaw A n).w w ≤ 1
  exact (single_le_sum (fun j _ => (wordLaw A n).pos j) (mem_univ w)).trans_eq (wordLaw A n).total

include hl hb ha hp hs hh in
lemma word_budget (hq : q ≤ r) :
    wordGrowth A l (log β) q - (r-q)*Free.logBudget A ≤ wordGrowth A l (log β) r := by
  have hK := (lengths A hl hb ha hp hs hh).1
  have : NeZero (volume.restrict (law A l).support) :=
    ⟨fun hz => hK.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) hz)⟩
  obtain ⟨x,hx,hq',hr'⟩ := ((ae_restrict_mem Measure.isClosed_support.measurableSet).and
    ((word_order A hl hb ha hp hs hh q).and (word_order A hl hb ha hp hs hh r))).exists
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  exact le_of_tendsto_of_tendsto (hq'.sub_const _) hr'
    ((eventually_gt_atTop 0).mono fun n h => (word_slopes A hn hu hx hq h).1)

end
end Astra.Fibres
