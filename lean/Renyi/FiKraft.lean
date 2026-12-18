import Renyi.FiFront

/-! # Packing inequality for prefix values that never merge -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

lemma population_lower (hl : l ≠ 0) (hS : front A l S) (hr : 0 < r)
    (hs : 1 ≤ ∑ w ∈ S, exp (-r * (w.1 : ℝ))) (n : ℕ) :
    exp (r * n - r * ((S.sup Prod.fst : ℕ) : ℝ)) ≤ population A l n := by
  let M := S.sup Prod.fst
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  by_cases hn : M ≤ n
  · calc
      _ = exp (r * n - r * M) * 1 := (mul_one _).symm
      _ ≤ exp (r * n - r * M) * ∑ w ∈ S, exp (-r * (w.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (exp_pos _).le
      _ ≤ ∑ w ∈ S, population A l (n-w.1) := by
        rw [mul_sum]
        refine sum_le_sum fun w hw => ?_
        have hw' := (hS.1 w hw).1
        have hlen : w.1 ≤ n := (le_sup hw).trans hn
        refine le_trans ?_ (ih (n-w.1) (by omega))
        rw [← exp_add,Nat.cast_sub hlen]
        exact le_of_eq (congrArg exp (by unfold M; ring))
      _ ≤ _ := front_pop hl hS hn
  refine le_trans (exp_le_one_iff.mpr (sub_nonpos.mpr ?_)) (one_population A l n)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) hr.le

lemma growth_le_rate (hl : l ≠ 0) (hS : front A l S) (hr : 0 < r)
    (hs : 1 ≤ ∑ w ∈ S, exp (-r * (w.1 : ℝ))) : r ≤ Low.rates A l 0 := by
  have ht : Tendsto (fun n : ℕ => r - r * ((S.sup Prod.fst : ℕ) : ℝ) / n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub
      (tendsto_const_nhds.div_atTop (a := r * ((S.sup Prod.fst : ℕ) : ℝ))
        tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto ht (population_limit A l) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := log_le_log (exp_pos _) (population_lower hl hS hr hs n)
  rw [log_exp] at he
  have hp : (0:ℝ) < n := by positivity
  simpa [sub_div,mul_div_cancel_right₀ _ hp.ne'] using div_le_div_of_nonneg_right he hp.le

/-- A Kraft inequality. The entries need not be words in a prefix code.
They have arbitrary lengths and all sufficiently long descendant sets are disjoint. -/
theorem packing_le (hl : l ≠ 0) (hu : |l| < 1) (hS : front A l S)
    (hh : Low.rates A l 0 ≤ -log |l|) : ∑ w ∈ S, |l|^w.1 ≤ 1 := by
  by_contra! h
  let f (r : ℝ) := ∑ w ∈ S, exp (-r * (w.1 : ℝ))
  have hc : Continuous f := by unfold f; fun_prop
  have h' : 1 < f (-log |l|) := by
    unfold f
    simpa only [neg_neg,mul_comm (log |l|),exp_nat_mul,exp_log (abs_pos.mpr hl)] using h
  obtain ⟨r,hr,hs⟩ := (hc.continuousAt.eventually (eventually_gt_nhds h')).exists_gt
  exact (hr.trans_le (growth_le_rate hl hS
    ((neg_pos.mpr (log_neg (abs_pos.mpr hl) hu)).trans hr) hs.le)).not_ge hh

end
end Astra.Fibres
