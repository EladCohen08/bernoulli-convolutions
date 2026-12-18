import Renyi.MObservation
import Renyi.MPositive

/-! # Invariance under a change of coordinates on the line -/
open Real MeasureTheory Metric Filter Topology
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {b d : ℝ}

lemma dimension_map (hf : Measurable f) (hg : Measurable g)
    (hb : 0 < b) (h : ∀ x y, dist (g y) (g x) = b * dist (f y) (f x))
    {x : Ω} (hd : LocalDimension (P.map f) (f x) d) :
    LocalDimension (P.map g) (g x) d := by
  have ht : Tendsto (fun r => r/b) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[>] 0)).mono_right
        nhdsWithin_le_nhds).div_const b
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr hb
  have hh := (tendsto_log_nhdsGT_zero.const_div_atBot (log b)).const_sub 1
  rw [sub_zero] at hh
  have hh' := (Tendsto.comp hd ht).mul hh
  rw [mul_one] at hh'
  refine hh'.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds),
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr h1 h2
  have he : g ⁻¹' closedBall (g x) r = f ⁻¹' closedBall (f x) (r/b) := by
    ext y
    rw [Set.mem_preimage,Set.mem_preimage,mem_closedBall,mem_closedBall,h,mul_comm,
      le_div_iff₀ hb]
  change 0 < r at hr
  simp only [Function.comp_apply,measureReal_def,
    Measure.map_apply hf measurableSet_closedBall,Measure.map_apply hg measurableSet_closedBall,he]
  rw [show (1:ℝ)-log b/log r = log (r/b)/log r by
    rw [log_div hr.ne' hb.ne',sub_div,div_self (log_neg hr h2).ne]]
  rw [div_mul_div_cancel₀ (log_neg (div_pos hr hb) h1).ne]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {l c : ℝ} (U : Path T l α) {a : Ω → ℝ}

lemma Path.affine_observation (ha : ∀ x, a x = c + b*U.A.d (U.f x)) (n : ℕ) (x : Ω) :
    observation T a l n x = (∑ i ∈ Finset.range n, l^i*c) + b*U.code.read n x := by
  change _ = _ + b*Many.partialSum U.A l n (U.symbols x)
  rw [observation,Many.partialSum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [ha,Path.symbols]; ring

omit [MeasurableSingletonClass α] in
lemma Path.affine_project (ha : ∀ x, a x = c + b*U.A.d (U.f x)) (x : Ω) :
    Stationary.project T a l x = (∑' i : ℕ, l^i*c) + b*U.project x := by
  have h := (summable_geometric_of_lt_one U.pos.le U.lt).mul_right c
  have h' := (Many.summable_term U.A U.pos.le U.lt (U.symbols x)).mul_left b
  rw [Stationary.project,Path.project,Many.series,← tsum_mul_left,← h.tsum_add h']
  exact tsum_congr fun i => by rw [ha,Path.symbols]; ring

lemma Path.affine_rate (ha : ∀ x, a x = c + b*U.A.d (U.f x)) (hb : 0 < b)
    (P : Measure Ω) (x : Ω) : pointRate P T a l x = U.code.localRate P x := by
  have he (n : ℕ) : information P T a l n x = U.code.info P n x := by
    simp only [information,U.affine_observation ha,add_right_inj,mul_right_inj' hb.ne',
      Code.info,Code.mass]
  unfold pointRate Code.localRate
  simp_rw [he]

theorem Path.affine_local [IsProbabilityMeasure P] (hT : MeasurePreserving T P P)
    (hd : Measurable a) (ha : ∀ x, a x = c + b*U.A.d (U.f x)) (hb : 0 < b) :
    ∀ᵐ x ∂P, LocalDimension (distribution P T a l) (Stationary.project T a l x)
      (min 1 (pointRate P T a l x / (-log l))) := by
  filter_upwards [U.local_dimension hT] with x hx
  rw [U.affine_rate ha hb]
  refine dimension_map U.measurable_project (Stationary.measurable_project hT.measurable hd _) hb ?_ hx
  intro x y
  rw [U.affine_project ha,U.affine_project ha,Real.dist_eq,Real.dist_eq,
    add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hb]

end
end Astra.Stationary
