import Renyi.MFEnergy

/-! # Pass from record statistics to level sets along all real radii -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} {x a b c q d : ℝ}

lemma heavy_of_level (h : x ∈ level μ a) (hb : a < b) : x ∈ heavy μ b := by
  intro he
  obtain ⟨C,hC⟩ := he
  obtain ⟨c,hc,hb'⟩ := exists_between hb
  have ht := (h.2.comp mesh_limit).eventually (eventually_lt_nhds hc)
  have hu := tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hb'))
  obtain ⟨n,hn,hn',hn0⟩ := (ht.and ((hu.eventually (eventually_gt_atTop C)).and
    (eventually_gt_atTop (0:ℕ)))).exists
  have hp := h.1 _ (mesh_pos n)
  have hl : log (μ.real (closedBall x (mesh n))) / (-(n:ℝ)) < c := by
    simpa only [Function.comp_def,mesh,log_exp] using hn
  have hr := (div_lt_iff_of_neg (by exact neg_neg_of_pos (by exact_mod_cast hn0) :
    -(n:ℝ) < 0)).mp hl
  apply (hC (Set.mem_range_self n)).not_gt
  apply hn'.trans
  change exp ((b-c)*(n:ℝ)) < μ.real (closedBall x (mesh n)) * exp (b*n)
  rw [← exp_log hp,← exp_add,exp_lt_exp]
  linarith

variable [IsProbabilityMeasure μ]

lemma lower_log (h : BddAbove (Set.range (score μ x b)))
    (hp : ∀ r : ℝ, 0 < r → 0 < μ.real (closedBall x r)) (hc : c < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), c < log (μ.real (closedBall x r)) / log r := by
  obtain ⟨C,hC⟩ := h
  have ht := (tendsto_log_nhdsGT_zero.const_mul_atBot (sub_pos.mpr hc)).eventually
    (eventually_lt_atBot (-log C - |b|))
  filter_upwards [ht,eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr0 hr1
  have hn := log_neg hr0 hr1
  let n := ⌊-log r⌋₊
  have he : (n:ℝ) ≤ -log r := Nat.floor_le (by linarith)
  have he' : -log r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hmesh : r ≤ mesh n := by
    rw [mesh,← log_le_iff_le_exp hr0]
    linarith
  have hu := log_le_log (mul_pos (hp r hr0) (exp_pos (b*n)))
    ((mul_le_mul_of_nonneg_right
      (measureReal_mono (closedBall_subset_closedBall hmesh)) (exp_pos _).le).trans
      (hC (Set.mem_range_self n)))
  rw [log_mul (hp r hr0).ne' (exp_pos _).ne',log_exp] at hu
  have hδ : b * (-log r - n) ≤ |b| := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self b) (sub_nonneg.mpr he)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
  rw [lt_div_iff_of_neg hn]
  linarith

theorem dim_level_le (hm : Low.Thick μ) (hq : 0 ≤ q)
    (hd : HasLqDimension μ q d) (a : ℝ) :
    dimH (level μ a) ≤ ENNReal.ofReal (a*q+(1-q)*d) := by
  have ht : Continuous (fun b : ℝ => ENNReal.ofReal (b*q+(1-q)*d)) :=
    ENNReal.continuous_ofReal.comp (show Continuous (fun b : ℝ => b*q+(1-q)*d) by fun_prop)
  apply ge_of_tendsto ((ht.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a)))
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  exact (dimH_mono (fun _ h => heavy_of_level h hb)).trans (dim_heavy hm hq hd b)

end
end Astra.Multifractal
