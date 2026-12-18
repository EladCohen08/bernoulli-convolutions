import Renyi.MFRecords

/-! # Counting record balls from the metric moment spectrum -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q a d : ℝ} {n : ℕ}

lemma moment_data (hm : Low.Thick μ) (q : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < moment μ q r ∧ Integrable (fun y => μ.real (closedBall y r) ^ (q-1)) μ := by
  rcases le_or_gt q 1 with h | h
  · exact ⟨zero_lt_one.trans_le (hm.one_le hr h),hm.integrable hr h⟩
  exact ⟨moment_pos μ h hr,moment_integrable μ h _⟩

lemma record_energy (hm : Low.Thick μ) (hq : 0 ≤ q) {x : ℝ}
    (h : x ∈ record μ a n) :
    exp (-a*q*n - cost a q) ≤ ∫ y in closedBall x (mesh (n+2)),
      μ.real (closedBall y (mesh (n+1))) ^ (q-1) ∂μ := by
  obtain ⟨hl,hu⟩ := record_bounds h
  have hp := (exp_pos _).trans_le hl
  have hi := (moment_data hm q (mesh_pos (n+1))).2
  have he := setIntegral_mono_on
    (integrable_const (exp (-a*q*n - cost a q) /
      μ.real (closedBall x (mesh (n+2))))).integrableOn
    (hi.integrableOn (s := closedBall x (mesh (n+2)))) measurableSet_closedBall
    (fun y hy => record_numerical hq hl (mass_compare x hy).1 ((mass_compare x hy).2.trans hu))
  rwa [setIntegral_const,smul_eq_mul,mul_div_cancel₀ _ hp.ne'] at he

lemma pack_record (hm : Low.Thick μ) (hq : 0 ≤ q) (a : ℝ) (n : ℕ) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤
      moment μ q (mesh (n+1)) / exp (-a*q*n - cost a q) ∧
      ∀ x ∈ record μ a n, ∃ y ∈ S, x ∈ closedBall y (2 * mesh n) := by
  have hi := (moment_data hm q (mesh_pos (n+1))).2
  suffices h : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ record μ a n →
      Separated S (2 * mesh n) →
      (S.card:ℝ) ≤ moment μ q (mesh (n+1)) / exp (-a*q*n - cost a q) by
    obtain ⟨S,_,_,hc,hs⟩ := packing (by have := mesh_pos n; positivity) h
    exact ⟨S,hc,hs⟩
  intro S hs hS
  rw [le_div_iff₀ (exp_pos _)]
  refine separated_energy (S := S) (r := mesh (n+2)) ?_ hi
    (fun _ => Real.rpow_nonneg measureReal_nonneg _) (fun x hx => record_energy hm hq (hs hx))
  exact fun x hx y hy he => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mesh_anti (Nat.le_add_right _ _)) (by norm_num)) (hS x hx y hy he)

omit [IsProbabilityMeasure μ] in
lemma moment_mesh (hd : HasLqDimension μ q d) :
    Tendsto (fun n : ℕ => log (moment μ q (mesh n)) / n) atTop (𝓝 ((1-q)*d)) := by
  have he := (hd.comp mesh_limit).neg
  simpa only [Function.comp_def,mesh,log_exp,div_neg,neg_neg,← neg_mul,neg_sub] using he

lemma record_asymptotics (hm : Low.Thick μ) (hd : HasLqDimension μ q d)
    {b : ℝ} (hb : a*q+(1-q)*d < b) :
    ∀ᶠ n : ℕ in atTop,
      moment μ q (mesh (n+1)) / exp (-a*q*n - cost a q) ≤ exp (b*n) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have he := (moment_mesh hd).eventually
    (eventually_lt_nhds (show (1-q)*d < c-a*q by linarith))
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hc')
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he, ht.eventually
    (eventually_ge_atTop (c-a*q+cost a q))] with n hn hu
  have hp := (moment_data hm q (mesh_pos (n+1))).1
  have hl := (div_lt_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).mp hn
  rw [Nat.cast_add,Nat.cast_one] at hl
  rw [div_le_iff₀ (exp_pos _),← exp_add,← log_le_iff_le_exp hp]
  linarith

theorem dim_heavy (hm : Low.Thick μ) (hq : 0 ≤ q) (hd : HasLqDimension μ q d) (a : ℝ) :
    dimH (heavy μ a) ≤ ENNReal.ofReal (a*q+(1-q)*d) := by
  choose S hc hs using pack_record hm hq a
  have he (b : ℝ) (hb : a*q+(1-q)*d < b) : dimH (heavy μ a) ≤ ENNReal.ofReal b := by
    refine dim_cover S ?_ ?_
    · filter_upwards [record_asymptotics hm hd hb] with n hn
      exact (hc n).trans hn
    intro x hx N
    obtain ⟨n,hn,hy⟩ := record_often μ x a hx N
    exact ⟨n,hn,hs n x hy⟩
  exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (a*q+(1-q)*d))))
    (eventually_mem_nhdsWithin.mono fun b hb => he b hb)

end
end Astra.Multifractal
