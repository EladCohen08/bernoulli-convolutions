import Renyi.MFComparison

/-! # The typical local dimension has a level set of exactly that dimension -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x a d : ℝ}

omit [IsProbabilityMeasure μ] in
lemma light_of_level (h : x ∈ level μ a) (hd : d < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), μ.real (closedBall x r) ≤ (r/2)^d := by
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  filter_upwards [h.2.eventually (eventually_gt_nhds hc'),
    shifted_powers (show (0:ℝ) < 2 by norm_num) zero_lt_one hc,
    eventually_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with r hr hr' hp hu
  rw [div_one] at hr'
  apply le_trans _ hr'
  rw [← log_le_log_iff (h.1 r hp) (rpow_pos_of_pos hp _),log_rpow hp]
  exact ((lt_div_iff_of_neg (log_neg hp hu)).mp hr).le

lemma restrict_light {s : Set ℝ} {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    (h : ∀ y ∈ s, ∀ r : ℝ, 0 < r → r < R → μ.real (closedBall y r) ≤ (r/2)^d) :
    μ.restrict s ≤ μH[d] := by
  apply small_ball_domination hd
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds (half_pos hR)).filter_mono
    nhdsWithin_le_nhds] with r hr hr' x
  change 0 < r at hr
  rw [measureReal_def,Measure.restrict_apply measurableSet_closedBall]
  rcases (closedBall x r ∩ s).eq_empty_or_nonempty with he | ⟨y,hy,hy'⟩
  · rw [he,measure_empty,ENNReal.toReal_zero]; exact rpow_nonneg hr.le _
  have he := h y hy' (2*r) (by positivity) (by linarith)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  refine le_trans (measureReal_mono ?_) he
  exact Set.inter_subset_left.trans (closedBall_subset_closedBall'
    (by linarith [mem_closedBall.mp hy,dist_comm x y]))

theorem typical_lower (h : μ (level μ a) ≠ 0) : ENNReal.ofReal a ≤ dimH (level μ a) := by
  by_contra! he
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp (bot_le.trans_lt hd))
  rw [← ENNReal.ofReal_coe_nnreal] at hd'
  have hda : (d:ℝ) < a := lt_of_not_ge fun h' => hd'.not_ge (ENNReal.ofReal_le_ofReal h')
  let E := fun n : ℕ => {x | x ∈ level μ a ∧ ∀ r : ℝ, 0 < r → r < mesh n →
    μ.real (closedBall x r) ≤ (r/2)^(d:ℝ)}
  have hE : level μ a ⊆ ⋃ n, E n := by
    intro x hx
    obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (light_of_level hx hda)
    obtain ⟨n,hn⟩ := ((tendsto_nhdsWithin_iff.mp mesh_limit).1.eventually
      (eventually_lt_nhds hu)).exists
    exact Set.mem_iUnion.mpr ⟨n,hx,fun _ hr hr' => hu' ⟨hr,hr'.trans hn⟩⟩
  apply h
  refine measure_mono_null hE (measure_iUnion_null fun n => ?_)
  have hl : μ.restrict (E n) ≤ μH[(d:ℝ)] :=
    restrict_light (mesh_pos n) hd0 fun _ hy => hy.2
  have hz := measure_zero_of_dimH_lt (Measure.absolutelyContinuous_of_le hl)
    ((dimH_mono (show E n ⊆ level μ a from fun _ hy => hy.1)).trans_lt hd)
  rwa [Measure.restrict_apply_self] at hz

theorem typical_dimension (hm : Low.Thick μ) (h : RandomSeries.ExactDimensional μ a) :
    dimH (level μ a) = ENNReal.ofReal a := by
  have ht : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  have he : μ Set.univ ≤ μ (level μ a) := by
    apply measure_mono_ae
    filter_upwards [h,ht] with x hx ht
    refine fun _ => ⟨fun r hr => ?_,hx⟩
    have hp := (Measure.mem_support_iff_forall _).mp ht _ (closedBall_mem_nhds x hr)
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  rw [measure_univ] at he
  suffices hu : dimH (level μ a) ≤ ENNReal.ofReal a by
    exact le_antisymm hu (typical_lower (zero_lt_one.trans_le he).ne')
  have hd : HasLqDimension μ 1 0 := by simp [HasLqDimension,moment]
  simpa using dim_level_le hm zero_le_one hd a

end
end Astra.Multifractal
