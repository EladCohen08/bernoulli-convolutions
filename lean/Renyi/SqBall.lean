import Renyi.SqDifferentiate
import Renyi.SqCriterion

/-! # Comparing the ball probability at a random point with finite-word probabilities -/
open MeasureTheory Metric Filter Topology Finset
open scoped Classical ENNReal
namespace Astra.Square
open Many (Alphabet partialSum seqLaw law)
open Renyi (HasDensityIn radius)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {l q r : ℝ}

lemma partial_error (hl : 0 < l) (hu : l < 1) (n : ℕ) (ω : ℕ → α) :
    |Many.series A l ω - partialSum A l n ω| ≤ radius l n := by
  rw [Many.series,partialSum,(Many.summable_term A hl.le hu ω).sum_add_tsum_nat_add n |>.symm,
    add_sub_cancel_left,← Real.norm_eq_abs]
  have he : HasSum (fun i : ℕ => l^n*l^i) (radius l n) := by
    simpa only [radius,one_div] using (hasSum_geometric_of_lt_one hl.le hu).mul_left (l^n)
  apply tsum_of_norm_bounded he
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hl _),abs_of_nonneg (A.lo _)]
  refine (mul_le_of_le_one_right (pow_pos hl _).le (A.hi _)).trans_eq ?_
  rw [pow_add,mul_comm]

def crowd (l : ℝ) (n : ℕ) (r x : ℝ) :=
  (wordLaw A n).pr (fun w => |x-Many.val A n l w| ≤ r)

lemma crowd_nn (l : ℝ) (n : ℕ) (r x : ℝ) : 0 ≤ crowd A l n r x :=
  Law.nonneg _ fun _ => flag_nonneg _

lemma crowd_avg (l : ℝ) (n : ℕ) (r : ℝ) :
    (wordLaw A n).E (fun w => crowd A l n r (Many.val A n l w)) = collision A l n r := by
  rw [collision,pairLaw,Law.pr,Law.prod_E]
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma partial_int (l : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    Integrable (fun ω => g (partialSum A l n ω)) (seqLaw A) := by
  let f := fun w => g (Many.val A n l w)
  have he (ω) : g (partialSum A l n ω) = f (Many.first n ω) := by
    rw [partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [he]
  exact (Integrable.of_finite (μ := (seqLaw A).map (Many.first n)) (f := f)).comp_measurable
    (Many.measurable_first n)

lemma ball_crowd (hl : 0 < l) (hu : l < 1) (n : ℕ) (r : ℝ) (ω : ℕ → α) :
    (law A l).real (closedBall (Many.series A l ω) r) ≤
      crowd A l n (r+2*radius l n) (partialSum A l n ω) := by
  let f := fun x => flag (|partialSum A l n ω - x| ≤ r+2*radius l n)
  let s := closedBall (Many.series A l ω) r
  have hs : MeasurableSet s := measurableSet_closedBall
  rw [← integral_indicator_one hs,Many.law,integral_map (Many.measurable_series A l).aemeasurable
    (measurable_one.indicator hs).aestronglyMeasurable]
  refine le_trans ?_ ((Many.prefix_expectation A l n f).trans (show _ =
    crowd A l n (r+2*radius l n) (partialSum A l n ω) from rfl)).le
  refine integral_mono_of_nonneg ?_ (partial_int A l n f) ?_
  · exact ae_of_all _ fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  filter_upwards with ξ
  by_cases hx : Many.series A l ξ ∈ s
  · have h1 : |Many.series A l ξ - Many.series A l ω| ≤ r := by
      rw [← Real.dist_eq]; exact mem_closedBall.mp hx
    have h2 : |partialSum A l n ω - partialSum A l n ξ| ≤ r+2*radius l n := by
      rw [abs_le]
      have h3 := abs_le.mp (partial_error A hl hu n ξ)
      have h4 := abs_le.mp (partial_error A hl hu n ω)
      constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2]
    rw [Set.indicator_of_mem hx]
    exact le_of_eq (flag_true h2).symm
  rw [Set.indicator_of_notMem hx]
  exact flag_nonneg _

lemma ratio_moment (hl : 0 < l) (hu : l < 1) (n : ℕ) (hr : 0 < r) (hq : 1 < q) :
    (∫ x, ratio (law A l) r x ^ (q-1) ∂law A l) ≤
      (wordLaw A n).E (fun w => (crowd A l n (r+2*radius l n) (Many.val A n l w) / (2*r))^(q-1)) := by
  let g := fun x => (crowd A l n (r+2*radius l n) x / (2*r))^(q-1)
  refine le_trans ?_ ((Many.prefix_expectation A l n g).trans (show _ = _ from rfl)).le
  rw [Many.law,integral_map (Many.measurable_series A l).aemeasurable
    (((ratio_meas _ _).pow_const _).aestronglyMeasurable)]
  refine integral_mono_of_nonneg ?_ (partial_int A l n g) ?_
  · exact ae_of_all _ fun _ => Real.rpow_nonneg (ratio_nn _ hr _) _
  exact ae_of_all _ fun ω => Real.rpow_le_rpow (ratio_nn _ hr _)
    (div_le_div_of_nonneg_right (ball_crowd A hl hu n r ω) (by positivity)) (sub_nonneg.mpr hq.le)

lemma ratio_square (hl : 0 < l) (hu : l < 1) (n : ℕ) (hr : 0 < r) :
    (∫ x, ratio (law A l) r x ^ ((2:ℝ)-1) ∂law A l) ≤
      collision A l n (r+2*radius l n)/(2*r) := by
  refine (ratio_moment A hl hu n hr (by norm_num : (1:ℝ)<2)).trans_eq ?_
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Law.div,crowd_avg]

end
end Astra.Square
