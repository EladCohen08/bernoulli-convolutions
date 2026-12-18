import Renyi.NLower
import Renyi.NAmbient
import Renyi.MLists

/-! # Computing dimensions for a source with subexponential dependence losses -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l q b C s : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ → ℝ}

lemma poly_cost (hC : 0 < C) (s : ℝ) :
    Tendsto (fun m : ℕ => log (C*(m:ℝ)^s) / m) atTop (𝓝 0) := by
  refine (Renyi.cost_small (log C) s).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [log_mul hC.ne' (by positivity),log_rpow (by positivity)]

namespace Path
variable (U : Path T l α)

omit [IsProbabilityMeasure P] in
lemma loss (hD : ∀ n, 1 ≤ D n) (hd : ∀ m, U.code.Decoupled P m (D m))
    (ht : Tendsto (fun n : ℕ => log (D n) / n) atTop (𝓝 0)) :
    U.code.SmallLoss P := by
  obtain ⟨C,s,hC,hk⟩ := Renyi.all_lists U.A U.pos U.lt
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_lt_nhds hε),
    (poly_cost hC s).eventually (eventually_lt_nhds hε)] with m hm h1 h2
  exact ⟨_,_,zero_lt_one.trans_le (hD m),by positivity,
    (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp h1,
    (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp h2,hd m,U.boundary (hk m hm)⟩

lemma lower_exponent (hq : 1 < q) (hD : ∀ n, 1 ≤ D n) (hd : ∀ m, U.code.Decoupled P m (D m))
    (ht : Tendsto (fun n : ℕ => log (D n) / n) atTop (𝓝 0))
    (hr : Tendsto (fun n : ℕ => U.code.R P q n / n) atTop (𝓝 (U.code.hq P q)))
    (hb : b < (q-1)*min 1 (U.code.hq P q / (-log l))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), b < log (moment (U.image P) q r) / log r := by
  obtain ⟨C,s,hC,hk⟩ := Renyi.all_lists U.A U.pos U.lt
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := ((hr.sub (hn.const_div_atTop (log 2/(q-1)))).sub
    (poly_cost hC s)).div_const (-log l)
  have h2 := ((((hn.const_div_atTop (log 2)).add ht).const_mul q).div_const (-log l))
  have hh := (((tendsto_const_nhds (x := (1:ℝ))).min h1).const_mul (q-1)).sub h2
  simp only [sub_zero,add_zero,mul_zero,zero_div] at hh
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (hh.eventually
    (eventually_gt_nhds hb))).exists
  have hp := zero_lt_one.trans_le (hD m)
  refine U.lower_one_cut hq hm hp (hd m) (by positivity) (hk m hm) ?_
  rw [log_mul (by norm_num) hp.ne']
  simpa only [sub_div,add_div,mul_div_assoc,div_div,mul_assoc] using h

theorem dimension (hq : 1 < q) (hD : ∀ n, 1 ≤ D n) (hd : ∀ m, U.code.Decoupled P m (D m))
    (ht : Tendsto (fun n : ℕ => log (D n) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => U.code.R P q n / n) atTop (𝓝 (U.code.hq P q)) ∧
    HasLqDimension (U.image P) q (min 1 (U.code.hq P q / (-log l))) := by
  have h := U.code.R_limit U.mt hq (U.loss hD hd ht)
  exact ⟨h,tendsto_order.mpr ⟨fun _ hb => U.lower_exponent hq hD hd ht h hb,
    fun _ hb => U.symbolic_upper hq h hb⟩⟩

end Path
end
end Astra.Stationary
