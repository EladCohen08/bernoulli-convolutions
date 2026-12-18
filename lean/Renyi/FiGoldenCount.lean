import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiSpacing

/-! # The two different exponents at the square root of the golden ratio -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

lemma golden_count : Low.rates fair φ⁻¹ 0 = log φ := by
  have hp := inv_pos.mpr goldenRatio_pos
  have hu := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hl : 1/2 < φ⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) goldenRatio_pos]
    exact goldenRatio_lt_two
  have hv : 0 < volume (Many.law fair φ⁻¹).support := by
    refine lt_of_lt_of_le ?_ (measure_mono (interval_support fair hl hu))
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_pos]
    exact one_div_pos.mpr (sub_pos.mpr hu)
  refine le_antisymm ?_ ?_
  swap
  · simpa only [abs_of_pos hp,inv_inv] using count_floor hp.ne' ((abs_of_pos hp).trans_lt hu) hv
  obtain ⟨C,hC,h⟩ := gap.count one_lt_goldenRatio (by norm_num)
  have ht : Tendsto (fun n : ℕ => log C/n+log φ) atTop (𝓝 (log φ)) := by
    simpa using (tendsto_const_nhds.div_atTop (a := log C)
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (log φ)
  apply le_of_tendsto_of_tendsto (population_limit fair φ⁻¹) ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := log_le_log (zero_lt_one.trans_le (one_population fair φ⁻¹ n)) (h n)
  rw [log_mul hC.ne' (pow_ne_zero n goldenRatio_ne_zero), log_pow] at he
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith only [he]

theorem exact_image : imageEntropy b = log φ := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have h := (population_limit fair l).comp ht
  rw [← golden_count]
  refine tendsto_nhds_unique h ((population_limit fair φ⁻¹).congr ?_)
  intro n
  rw [Function.comp_apply,grid_count,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem exact_words : expansionRate b = log (2/b) := by
  have hc := beta_counts b_gt b_lt b_alg nonexceptional.1 nonexceptional.2
  apply hc.2.2.2.1.mpr
  exact high_entropy.le.trans ((hTop_sandwich fair l (by norm_num : (1:ℝ)<2)).1.trans
    (Renyi.h_le_Shannon fair l (by norm_num : (1:ℝ)<2)))

theorem two_rates :
    (¬ Density.NoOverlap b⁻¹) ∧ 0 < log b ∧ log b < log (2/b) ∧
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(b-1))),
      Tendsto (fun n : ℕ => log ((betaSums b n x).card : ℝ)/n) atTop (𝓝 (log b)) ∧
      Tendsto (fun n : ℕ => log ((betaWords b n x).card : ℝ)/n) atTop (𝓝 (log (2/b))) := by
  have hc := (beta_counts b_gt b_lt b_alg nonexceptional.1 nonexceptional.2).2.2.2.2
  have he := (beta_gain b_gt b_lt b_alg nonexceptional.1 nonexceptional.2).mpr collision
  have hs : imageEntropy b - log b = log b := by
    rw [exact_image,← b_sq,log_pow,Nat.cast_ofNat]
    ring
  rw [hs,exact_words] at hc he
  exact ⟨collision,log_pos b_gt,he,hc⟩

#print axioms two_rates

end
end Astra.Fibres.TestCase
