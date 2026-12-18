import Renyi.MFBuild
import Renyi.SignedBounds

/-! # Affine changes preserve the two mass estimates -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} {a b D : ℝ}

lemma shifted_powers {u v c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : u < v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (r/d)^v ≤ (r/c)^u := by
  have ht := tendsto_log_nhdsGT_zero.const_mul_atBot (sub_pos.mpr h)
  filter_upwards [ht.eventually (eventually_le_atBot (v*log d-u*log c)),
    eventually_mem_nhdsWithin] with r hr hr0
  change 0 < r at hr0
  rw [← log_le_log_iff (rpow_pos_of_pos (div_pos hr0 hd) v)
    (rpow_pos_of_pos (div_pos hr0 hc) u),log_rpow (div_pos hr0 hd),log_rpow (div_pos hr0 hc),
    log_div hr0.ne' hc.ne',log_div hr0.ne' hd.ne']
  linarith only [hr]

theorem Witness.affine (h : Witness μ a b) (c : ℝ) (hd : 0 < D) :
    Witness (μ.map (fun x => c+D*x)) a b := by
  let f := fun x => c+D*x
  have hf : Function.Surjective f := fun y => ⟨(y-c)/D,by
    unfold f
    rw [mul_div_cancel₀ _ hd.ne']; ring⟩
  have hm : MeasurableEmbedding f := by
    apply MeasurableEmbedding.of_measurable_inverse (g := fun y => (y-c)/D)
    · unfold f; fun_prop
    · rw [hf.range_eq]; exact MeasurableSet.univ
    · fun_prop
    intro x
    dsimp only [f]
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hd.ne']
  have he (τ : Measure ℝ) (y r : ℝ) :
      (τ.map f).real (closedBall (f y) r) = τ.real (closedBall y (r/D)) := by
    have hs : f ⁻¹' closedBall (f y) r = closedBall y (r/D) := by
      ext x
      rw [Set.mem_preimage,mem_closedBall,mem_closedBall,Real.dist_eq,Real.dist_eq,le_div_iff₀' hd]
      simp only [f,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hd]
    rw [measureReal_def,Measure.map_apply hm.measurable measurableSet_closedBall,hs]
    rfl
  have ht : Tendsto (fun r : ℝ => r/D) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [zero_div] using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
        from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const D,
      eventually_mem_nhdsWithin.mono fun _ hr => div_pos hr hd⟩
  obtain ⟨ρ,hi,hρ,hu⟩ := h
  refine ⟨ρ.map f,?_,?_,?_⟩
  · constructor
    rw [Measure.map_apply hm.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  · intro u hu hb
    obtain ⟨v,hv,hv'⟩ := exists_between hb
    filter_upwards [shifted_powers zero_lt_one hd hv,
      ht.eventually (hρ v (hu.trans hv) hv')] with r hr hr' z
    obtain ⟨y,rfl⟩ := hf z
    rw [he]
    exact (hr' y).trans (by simpa only [div_one] using hr)
  rw [hm.ae_map_iff]
  filter_upwards [hu] with y hy
  intro v hv
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  filter_upwards [shifted_powers hd zero_lt_one hu',ht.eventually (hy u hu)] with r hr hr'
  rw [he]
  rw [div_one] at hr
  exact hr.trans hr'

end
end Astra.Multifractal
