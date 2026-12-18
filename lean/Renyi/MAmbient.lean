import Renyi.MScales

/-! # The pointwise upper dimension of any probability on the line is at most one -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {M r u b : ℝ}

lemma light_interval (hm : 0 ≤ M) (hr : 0 < r) (hu : r ≤ 1) (hp : 0 < u) :
    μ.real {x | |x| ≤ M ∧ μ.real (closedBall x r) < u} ≤ (2*M+1)/r * u := by
  let S (j : ℕ) := {x | (j:ℝ) ≤ (x+M)/r ∧ (x+M)/r < j+1 ∧
    μ.real (closedBall x r) < u}
  let N := ⌊2*M/r⌋₊ + 1
  have he : {x | |x| ≤ M ∧ μ.real (closedBall x r) < u} ⊆ ⋃ j ∈ range N, S j := by
    intro x hx
    obtain ⟨hl,hh⟩ := abs_le.mp hx.1
    have hy : (x+M)/r ≤ 2*M/r := div_le_div_of_nonneg_right (by linarith) hr.le
    exact Set.mem_iUnion₂.mpr ⟨⌊(x+M)/r⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hy)),
      Nat.floor_le (div_nonneg (by linarith) hr.le),Nat.lt_floor_add_one _,hx.2⟩
  have ht (j : ℕ) : μ.real (S j) ≤ u := by
    rcases (S j).eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,measureReal_empty]; exact hp.le
    refine (measureReal_mono ?_ (measure_ne_top μ (closedBall x r))).trans hx.2.2.le
    intro y hy
    rw [mem_closedBall,Real.dist_eq,abs_le]
    have a := (le_div_iff₀ hr).mp hx.1
    have b := (div_lt_iff₀ hr).mp hx.2.1
    have c := (le_div_iff₀ hr).mp hy.1
    have d := (div_lt_iff₀ hr).mp hy.2.1
    constructor <;> linarith
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_sum (g := fun _ => u) (fun j _ => ht j)).trans ?_))
  rw [sum_const,card_range,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  unfold N
  rw [Nat.cast_add,Nat.cast_one]
  have hf := Nat.floor_le (show 0 ≤ 2*M/r by positivity)
  rw [add_div]
  linarith [(one_le_div hr).mpr hu]

lemma ambient_bdd (M : ℕ) (hb : 1 < b) :
    ∀ᵐ x ∂μ, |x| ≤ (M:ℝ) → ∀ᶠ r in 𝓝[>] (0:ℝ), Low.exponent μ r x < b := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  let l := exp (-1)
  have hl : 0 < l := exp_pos _
  have hu : l < 1 := exp_lt_one_iff.mpr (by norm_num)
  let E := fun n : ℕ => {x : ℝ | |x| ≤ (M:ℝ) ∧ μ.real (closedBall x (1*l^n)) < exp (-(a*n))}
  have hs (n : ℕ) : μ.real (E n) ≤ exp (log (2*(M:ℝ)+1)+(1-a)*n) := by
    refine (light_interval μ (Nat.cast_nonneg M) (mul_pos one_pos (pow_pos hl n))
      (by rw [one_mul]; exact pow_le_one₀ hl.le hu.le) (exp_pos (-(a*n)))).trans_eq ?_
    rw [one_mul,show l = exp (-1) by rfl,← exp_nat_mul,exp_add (log _),
      exp_log (by positivity),div_mul_eq_mul_div, mul_div_assoc,← exp_sub]
    congr 2
    ring
  filter_upwards [exponential_bc (sub_neg.mpr ha) (Eventually.of_forall hs)] with x hx he
  refine upper_at_scales hl hu one_pos (a := a) ?_ ?_
  · unfold l; rwa [log_exp,neg_neg,div_one]
  filter_upwards [hx] with n hn
  exact le_of_not_gt (fun h => hn ⟨he,h⟩)

theorem ambient_upper :
    ∀ᵐ x ∂μ, ∀ b : ℝ, 1 < b → ∀ᶠ r in 𝓝[>] (0:ℝ), Low.exponent μ r x < b := by
  filter_upwards [ae_all_iff.mpr (fun M : ℕ => ae_all_iff.mpr fun n : ℕ =>
    ambient_bdd μ M (lt_add_of_pos_right 1 (by positivity : 0 < 1/((n:ℝ)+1))))] with x hx b hb
  obtain ⟨M,hM⟩ := exists_nat_gt |x|
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (eventually_lt_nhds (sub_pos.mpr hb))).exists
  filter_upwards [hx M n hM.le] with r hr
  exact hr.trans (by linarith)

end
end Astra.Stationary
