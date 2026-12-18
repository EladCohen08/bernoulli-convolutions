import Renyi.MTail

/-! # Convergence in mean for exact information -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]

namespace Code
variable (C : Code T)

lemma rate_range (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂P, 0 ≤ C.localRate P x ∧ C.localRate P x ≤ C.size + 1 := by
  filter_upwards [C.regular_ae P] with x hx
  exact ⟨C.localRate_nn P hx,liminf_le_of_frequently_le hx.2.frequently (C.lower_bound P x)⟩

lemma integrable_rate (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (C.localRate P) P := by
  refine Integrable.of_bound (C.localRate_meas P).aestronglyMeasurable (C.size+1) ?_
  filter_upwards [C.rate_range P] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

lemma truncated_L1 (hT : MeasurePreserving T P P) :
    Tendsto (fun n => ∫ x, |min (C.info P n x) (C.size+1) - C.localRate P x| ∂P)
      atTop (𝓝 0) := by
  let f := fun n x => |min (C.info P n x) (C.size+1) - C.localRate P x|
  have hi (n) : Measurable (f n) :=
    continuous_abs.measurable.comp (((C.info_meas P n).min measurable_const).sub (C.localRate_meas P))
  have hb (n) : ∀ᵐ x ∂P, ‖f n x‖ ≤ (fun _ => C.size+1) x := by
    filter_upwards [C.rate_range P] with x hx
    unfold f
    rw [Real.norm_of_nonneg (abs_nonneg _),abs_le]
    have h : 0 ≤ min (C.info P n x) (C.size+1) :=
      le_min (C.info_nn P n x) (hx.1.trans hx.2)
    constructor <;> linarith [min_le_right (C.info P n x) (C.size+1)]
  have hh : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 ((fun _ : Ω => (0:ℝ)) x)) := by
    filter_upwards [C.information_limit hT,C.regular_ae P] with x hx hr
    have h := (hx.sub_const (C.localRate P x)).abs
    rw [sub_self,abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.2] with n hn
    simp only [f,min_eq_left hn]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _
    (fun n => (hi n).aestronglyMeasurable) (integrable_const _) hb hh

theorem mean_limit (hT : MeasurePreserving T P P) :
    Tendsto (fun n => ∫ x, |C.info P n x - C.localRate P x| ∂P) atTop (𝓝 0) := by
  have he := (C.truncated_L1 hT).add
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at he
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ he
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans ?_ (add_le_add le_rfl (C.excess P hn))
  have hmin : Integrable (fun x => min (C.info P n x) (C.size+1)) P :=
    C.integrable_read P n (fun z => min (-log (C.mass P n z)/n) (C.size+1))
  have h1 : Integrable (fun x => |min (C.info P n x) (C.size+1) - C.localRate P x|) P :=
    (hmin.sub (C.integrable_rate P)).norm
  have h2 : Integrable (fun x => max 0 (C.info P n x - (C.size+1))) P :=
    C.integrable_read P n (fun z => max 0 (-log (C.mass P n z)/n - (C.size+1)))
  rw [← integral_add h1 h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h1.add h2) ?_
  filter_upwards with x
  change |C.info P n x-C.localRate P x| ≤ |min (C.info P n x) (C.size+1)-C.localRate P x| +
    max 0 (C.info P n x-(C.size+1))
  rcases le_total (C.info P n x) (C.size+1) with h|h
  · simp [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (C.size+1-C.localRate P x),
    neg_le_abs (C.size+1-C.localRate P x)]

lemma mean_integral (hT : MeasurePreserving T P P) :
    Tendsto (fun n => ∫ x, C.info P n x ∂P) atTop (𝓝 (∫ x, C.localRate P x ∂P)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) ?_
    (C.mean_limit hT))
  intro n
  rw [← integral_sub (C.integrable_info P n) (C.integrable_rate P)]
  exact norm_integral_le_integral_norm _

end Code

theorem mean {d : Ω → ℝ} {l : ℝ} (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) : MeanFormula P T d l := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  let C := observeCode hT.measurable hd hf hl
  refine ⟨(C.mean_integral hT).congr ?_,C.mean_limit hT⟩
  intro n
  change (∫ x, information P T d l n x ∂P) = _
  unfold information entropy
  rw [integral_div]

end
end Astra.Stationary
#print axioms Astra.Stationary.mean
