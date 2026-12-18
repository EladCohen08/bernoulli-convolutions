import Renyi.MCross

/-! # Transfer from the second moment of an independent comparison measure -/
open Real MeasureTheory Metric Filter Topology
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (P : Measure X) {Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {l d a s C : ℝ}

lemma zoom_pos (hl : 0 < l) (hu : l < 1) :
    Tendsto (fun n : ℕ => l^n) atTop (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu,
    Eventually.of_forall fun n => pow_pos hl n⟩

lemma second_decay (h : HasLqDimension Q 2 d) (hl : 0 < l) (hu : l < 1)
    (hc : 0 < C) (hd : a < d * (-log l)) :
    ∀ᶠ n : ℕ in atTop, moment Q 2 (C*l^n) ≤ exp (-(a*n)) := by
  have ht := (h.scale hc).comp (zoom_pos hl hu)
  rw [show (2:ℝ)-1=1 by norm_num,one_mul] at ht
  have he : a / (-log l) < d := (div_lt_iff₀ (neg_pos.mpr (log_neg hl hu))).mpr hd
  filter_upwards [ht.eventually (eventually_gt_nhds he),eventually_gt_atTop 0] with n hn hn'
  have hn'' := (show a / (-log l) < log (moment Q 2 (C*l^n)) / log (l^n) from hn)
  have hi := (lt_div_iff_of_neg (log_neg (pow_pos hl n) (pow_lt_one₀ hl.le hu hn'.ne'))).mp hn''
  rw [log_pow] at hi
  have he' : a / (-log l) * (n*log l) = -(a*n) := by field_simp [(log_neg hl hu).ne]
  rw [he'] at hi
  exact (log_le_log_iff (moment_pos Q (by norm_num) (mul_pos hc (pow_pos hl n))) (exp_pos _)).mp
    (by rw [log_exp]; exact hi.le)

lemma cross_decay (h : HasLqDimension Q 2 d) (hl : 0 < l) (hu : l < 1)
    (hc : 0 < C) (hd : a+4*s < d * (-log l)) :
    ∀ᶠ n : ℕ in atTop, exp (s*n) * Q.real {x | exp (-(a*n)) ≤ P.real (closedBall x (C*l^n))}
      ≤ exp (log 2 + (-s)*n) := by
  filter_upwards [second_decay h hl hu (show 0 < 2*C by positivity) hd] with n hn
  rw [mul_assoc] at hn
  refine (mul_le_mul_of_nonneg_left
    (cross P Q (C*l^n) (exp_pos (-(a*n))) (exp_pos (-((a+2*s)*n)))) (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hn (exp_pos _).le)) (exp_pos _).le).trans_eq ?_
  rw [← exp_sub,← exp_sub,mul_add,← exp_add,← exp_add,exp_add (log 2),exp_log (by norm_num),two_mul]
  ring_nf

lemma cross_bc {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (h : HasLqDimension Q 2 d) (hl : 0 < l) (hu : l < 1)
    (hc : 0 < C) (hs : 0 < s) (hd : a+4*s < d * (-log l))
    (he : ∀ n : ℕ, μ.real (E n) ≤
      exp (s*n) * Q.real {x | exp (-(a*n)) ≤ P.real (closedBall x (C*l^n))}) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n :=
  exponential_bc (neg_neg_of_pos hs)
    ((cross_decay P h hl hu hc hd).mono fun n hn => (he n).trans hn)

end
end Astra.Stationary
