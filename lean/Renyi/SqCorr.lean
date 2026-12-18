import Renyi.SqReal

/-! # Correlation integrals and signed real contractions -/
open Real MeasureTheory Metric Finset Filter Topology
open scoped Classical
namespace Astra.Square
open Many (Alphabet law partialSum seqLaw)
open Renyi (radius radius_pos HasDensityIn)
noncomputable section

def correlation (μ : Measure ℝ) (r : ℝ) := ∫ x, μ.real (closedBall x r) ∂μ

lemma ball_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (fun x => μ.real (closedBall x r)) μ := by
  refine Integrable.of_bound (ball_meas μ r).ennreal_toReal.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

lemma correlation_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (correlation μ) := fun _ _ h => integral_mono
      (ball_integrable _ _) (ball_integrable _ _) (fun _ =>
        measureReal_mono (closedBall_subset_closedBall h))

lemma density_of_corr {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℕ → ℝ}
    {K : ℝ} (hp : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0))
    (h : ∀ n, correlation μ (r n) ≤ K*r n) : HasDensityIn μ 2 := by
  apply density_of_ball_bound (K := K/2) (by norm_num) hp ht
  intro n
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,ratio,integral_div]
  apply (div_le_iff₀ (by have := hp n; positivity)).mpr
  exact (h n).trans_eq (by ring)

variable {α : Type} [Fintype α] (A : Alphabet α) {l a r s : ℝ}

lemma signed_sum (hu : |l| < 1) (ω : ℕ → α) :
    Summable (fun i => l^i * A.d (ω i)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg _) hu)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (A.lo _)]
  exact mul_le_of_le_one_right (by positivity) (A.hi _)

lemma signed_error (ha : |l| = a) (hu : a < 1) (n : ℕ) (ω : ℕ → α) :
    |Many.series A l ω - partialSum A l n ω| ≤ radius a n := by
  have hl : 0 ≤ a := ha ▸ abs_nonneg l
  rw [Many.series,partialSum,← (signed_sum A (ha.trans_lt hu) ω).sum_add_tsum_nat_add n,
    add_sub_cancel_left,← Real.norm_eq_abs]
  have he : HasSum (fun i : ℕ => a^n*a^i) (radius a n) := by
    simpa only [radius,one_div] using (hasSum_geometric_of_lt_one hl hu).mul_left (a^n)
  apply tsum_of_norm_bounded he
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow,ha,abs_of_nonneg (A.lo _)]
  refine (mul_le_of_le_one_right (by positivity) (A.hi _)).trans_eq ?_
  rw [pow_add,mul_comm]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma corr_crowd (ha : |l| = a) (hu : a < 1) (n : ℕ) (r : ℝ) (ω : ℕ → α) :
    crowd A l n (r-2*radius a n) (partialSum A l n ω) ≤
      (law A l).real (closedBall (Many.series A l ω) r) ∧
    (law A l).real (closedBall (Many.series A l ω) r) ≤
      crowd A l n (r+2*radius a n) (partialSum A l n ω) := by
  let f := fun t x => flag (|partialSum A l n ω - x| ≤ t)
  let S := closedBall (Many.series A l ω) r
  have hs : MeasurableSet S := measurableSet_closedBall
  have h1 (t) : crowd A l n t (partialSum A l n ω) =
      ∫ ξ, f t (partialSum A l n ξ) ∂seqLaw A :=
    (Many.prefix_expectation A l n (f t)).symm
  have h2 (ξ) : S.indicator (fun _ => (1:ℝ)) (Many.series A l ξ) =
      flag (|Many.series A l ω - Many.series A l ξ| ≤ r) := by
    simp only [Set.indicator,flag,S,mem_closedBall,dist_comm (Many.series A l ξ),Real.dist_eq]
  have hi : Integrable (fun ξ => S.indicator (fun _ => (1:ℝ)) (Many.series A l ξ)) (seqLaw A) :=
    ((integrable_const _).indicator hs).comp_measurable (Many.measurable_series A l)
  rw [← integral_indicator_one hs,Many.law,integral_map (Many.measurable_series A l).aemeasurable
    (measurable_one.indicator hs).aestronglyMeasurable,h1,h1]
  constructor
  · apply integral_mono (partial_int A l n _) hi
    intro ξ
    dsimp only [f]
    rw [h2]
    apply flag_mono
    intro h
    have h3 := abs_le.mp (signed_error A ha hu n ξ)
    have h4 := abs_le.mp (signed_error A ha hu n ω)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  apply integral_mono hi (partial_int A l n _)
  intro ξ
  dsimp only [f]
  rw [h2]
  apply flag_mono
  intro h
  have h3 := abs_le.mp (signed_error A ha hu n ξ)
  have h4 := abs_le.mp (signed_error A ha hu n ω)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

lemma corr_sandwich (ha : |l| = a) (hu : a < 1) (n : ℕ) (r : ℝ) :
    collision A l n (r-2*radius a n) ≤ correlation (law A l) r ∧
    correlation (law A l) r ≤ collision A l n (r+2*radius a n) := by
  let g := fun t => crowd A l n t
  have he (t) : collision A l n t = ∫ ω, g t (partialSum A l n ω) ∂seqLaw A :=
    (crowd_avg A l n t).symm.trans (Many.prefix_expectation A l n (g t)).symm
  have hi : Integrable (fun ω => (law A l).real (closedBall (Many.series A l ω) r)) (seqLaw A) :=
    (ball_integrable (law A l) r).comp_measurable (Many.measurable_series A l)
  have hh : correlation (law A l) r = ∫ ω, (law A l).real
      (closedBall (Many.series A l ω) r) ∂seqLaw A :=
    integral_map (Many.measurable_series A l).aemeasurable
      (ball_meas (law A l) r).ennreal_toReal.aestronglyMeasurable
  rw [he,hh,he]
  exact ⟨integral_mono (partial_int A l n _) hi (fun ω => (corr_crowd A ha hu n r ω).1),
    integral_mono hi (partial_int A l n _) (fun ω => (corr_crowd A ha hu n r ω).2)⟩

end
end Astra.Square
