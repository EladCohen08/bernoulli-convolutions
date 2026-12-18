import Renyi.FiBounds

/-! # Almost-sure conditional pressure at all nonnegative orders -/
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

omit [MeasurableSingletonClass α] in
lemma exponent_mono {g : ℝ} (h : ∀ q n, 0 < Z A l q n x) (hg : q ≤ g) (n : ℕ) :
    exponent A l g x n ≤ exponent A l q x n :=
  div_le_div_of_nonneg_right (log_le_log (h _ _) (Z_anti A l n x hg)) (by positivity)

include hl hb ha hp hs hh

/-- A single set of full length in the support works for every q ≥ 0.
Exponents are logarithms per digit. The finite sums count distinct positions. -/
theorem simultaneous :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ q : ℝ, 0 ≤ q →
      Tendsto (exponent A l q x) atTop (𝓝 (growth A l (log β) q)) := by
  have H := ae_all_iff.mpr fun r : {r : ℚ // 0 ≤ (r:ℝ)} =>
    fixed_order A hl hb ha hp hs hh r.prop
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  filter_upwards [H,ae_restrict_mem Measure.isClosed_support.measurableSet] with x hx hs'
  have hm := Z_pos hn hu hs'
  intro q hq
  rcases hq.eq_or_lt with rfl|hq
  · simpa using hx ⟨0,by simp⟩
  let g := growth A l (log β)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have he : Continuous (fun r => g q - (r-q)*Free.logBudget A) := by fun_prop
    obtain ⟨r,hr,hh'⟩ := (he.continuousAt.eventually (eventually_gt_nhds
      (by simpa [g] using hc : c < g q - (q-q)*Free.logBudget A))).exists_gt
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr
    have hs0 := (hq.trans hs).le
    have hg : c < g s := by
      apply lt_of_lt_of_le _ (growth_lower hh.le hq.le hs.le)
      exact lt_of_lt_of_le hh' (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hs'.le _) (Free.logBudget_nn A)) _)
    filter_upwards [(hx ⟨s,hs0⟩).eventually (eventually_gt_nhds hg)] with n h using
      h.trans_le (exponent_mono A hm hs.le n)
  intro c hc
  have he : Continuous (fun r => g q + (q-r)*Free.logBudget A) := by fun_prop
  obtain ⟨r,hr,hr0,hh'⟩ := ((eventually_gt_nhds hq).and (he.continuousAt.eventually
    (eventually_lt_nhds (by simpa [g] using hc : g q + (q-q)*Free.logBudget A < c)))).exists_lt
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr
  have hs0 := (hr0.trans hs).le
  have hg : g s < c := by
    refine lt_of_le_of_lt ?_ hh'
    exact (sub_le_iff_le_add.mp (growth_lower hh.le hs0 hs'.le)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (sub_le_sub_left hs.le _) (Free.logBudget_nn A)))
  filter_upwards [(hx ⟨s,hs0⟩).eventually (eventually_lt_nhds hg)] with n h using
    (exponent_mono A hm hs'.le n).trans_lt h

theorem count_limit :
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (fun n : ℕ => log ((prefixes A l n x).card : ℝ)/n) atTop
        (𝓝 (Low.rates A l 0 - log β)) := by
  filter_upwards [fixed_order A hl hb ha hp hs hh le_rfl] with x hx
  unfold exponent at hx
  simpa only [Z_zero,growth_zero hh.le] using hx

#print axioms simultaneous
#print axioms count_limit

end
end Astra.Fibres
