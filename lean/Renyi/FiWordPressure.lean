import Renyi.FiWordSlope

/-! # Simultaneous count and pressure of words, including exact overlaps -/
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
include hl hb ha hp hs hh

/-- Word probabilities are positive, so the word version covers every real order.
It sums over words, retaining all multiplicities after a collision. -/
theorem word_pressure :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ q : ℝ,
      Tendsto (wordExponent A l q x) atTop (𝓝 (wordGrowth A l (log β) q)) := by
  have H := ae_all_iff.mpr fun r : ℚ => word_order A hl hb ha hp hs hh r
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  filter_upwards [H,ae_restrict_mem Measure.isClosed_support.measurableSet] with x hx hs'
  intro q
  let g := wordGrowth A l (log β)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have he : Continuous (fun r => g q - (r-q)*Free.logBudget A) := by fun_prop
    obtain ⟨r,hr,hh'⟩ := (he.continuousAt.eventually (eventually_gt_nhds
      (by simpa [g] using hc : c < g q - (q-q)*Free.logBudget A))).exists_gt
    obtain ⟨s,hs0,hs1⟩ := exists_rat_btwn hr
    have hg : c < g s := by
      refine lt_of_lt_of_le ?_ (word_budget A hl hb ha hp hs hh hs0.le)
      exact lt_of_lt_of_le hh' (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hs1.le _) (Free.logBudget_nn A)) _)
    filter_upwards [(hx s).eventually (eventually_gt_nhds hg),eventually_gt_atTop 0]
      with n h h0 using h.trans_le (word_slopes A hn hu hs' hs0.le h0).2
  intro c hc
  have he : Continuous (fun r => g q + (q-r)*Free.logBudget A) := by fun_prop
  obtain ⟨r,hr,hh'⟩ := (he.continuousAt.eventually (eventually_lt_nhds
    (by simpa [g] using hc : g q + (q-q)*Free.logBudget A < c))).exists_lt
  obtain ⟨s,hs0,hs1⟩ := exists_rat_btwn hr
  have hg : g s < c := by
    refine lt_of_le_of_lt ?_ hh'
    exact (sub_le_iff_le_add.mp (word_budget A hl hb ha hp hs hh hs1.le)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (sub_le_sub_left hs0.le _) (Free.logBudget_nn A)))
  filter_upwards [(hx s).eventually (eventually_lt_nhds hg),eventually_gt_atTop 0]
    with n h h0 using (word_slopes A hn hu hs' hs1.le h0).2.trans_lt h

theorem word_count :
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (fun n : ℕ => log ((words A l n x).card : ℝ)/n) atTop
        (𝓝 (log (Fintype.card α) - log β *
          firstSlope (metricPressure (Low.rates (escort A 0) l) (log β)))) := by
  filter_upwards [word_order A hl hb ha hp hs hh 0] with x hx
  unfold wordExponent at hx
  simpa [wordZ,wordGrowth,normalizer] using hx

#print axioms word_pressure
#print axioms word_count

end
end Astra.Fibres
