import Renyi.MShannon

/-! # A lower bound on the number of common labels in a rate window -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    {P : Measure Ω} [IsProbabilityMeasure P] {b c : ℝ}

def window (P : Measure Ω) (b c : ℝ) :=
  {x | b < C.localRate P x ∧ C.localRate P x < c}

lemma window_meas (P : Measure Ω) (b c : ℝ) : MeasurableSet (C.window P b c) :=
  (measurableSet_lt measurable_const (C.localRate_meas P)).inter
    (measurableSet_lt (C.localRate_meas P) measurable_const)

lemma common_ae (hT : MeasurePreserving T P P) (c : ℝ) :
    ∀ᵐ x ∂P, C.localRate P x < c →
      ∀ᶠ m in atTop, C.read m x ∈ C.common P c m := by
  filter_upwards [C.information_limit hT,C.regular_ae P] with x hx hr hh
  filter_upwards [hx.eventually (eventually_lt_nhds hh),eventually_gt_atTop 0] with m hm hm'
  exact (C.common_iff P hm' x (hr.1 m)).mpr hm.le

lemma light_ae (hT : MeasurePreserving T P P) (b : ℝ) :
    ∀ᵐ x ∂P, b < C.localRate P x →
      ∀ᶠ m in atTop, C.mass P m (C.read m x) < exp (-(b*m)) := by
  filter_upwards [C.information_limit hT,C.regular_ae P] with x hx hr hh
  filter_upwards [hx.eventually (eventually_gt_nhds hh),eventually_gt_atTop 0] with m hm hm'
  exact lt_of_not_ge (fun h => hm.not_ge ((C.common_iff P hm' x (hr.1 m)).mp
    (mem_filter.mpr ⟨C.mem m x,h⟩)))

lemma common_lower (hT : MeasurePreserving T P P) (h : P (C.window P b c) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop, η*exp (b*m) ≤ (C.common P c m).card := by
  let A := C.window P b c
  have hp : 0 < P.real A := ENNReal.toReal_pos h (measure_ne_top _ _)
  let G (m : ℕ) := {x | C.read m x ∈ C.common P c m ∧
    C.mass P m (C.read m x) < exp (-(b*m))}
  have hg (m : ℕ) : MeasurableSet (G m) :=
    ((C.meas m) (C.common P c m).measurableSet).inter
      (measurableSet_lt (C.mass_meas P m) measurable_const)
  have ht : Tendsto (fun m => P.real (A \ G m)) atTop (𝓝 0) := by
    apply rare_limit (fun m => (C.window_meas P b c).diff (hg m))
    filter_upwards [C.light_ae hT b,C.common_ae hT c] with x hx hy
    by_cases ha : x ∈ A
    · filter_upwards [hx ha.1,hy ha.2] with m h1 h2
      exact fun h => h.2 ⟨h2,h1⟩
    exact Eventually.of_forall fun _ h => ha h.1
  refine ⟨P.real A/2,half_pos hp,?_⟩
  filter_upwards [ht.eventually (eventually_lt_nhds (half_pos hp))] with m hm
  have he : P.real A ≤ P.real (A \ G m) + P.real (G m) := by
    refine (measureReal_mono ?_ (measure_ne_top P ((A \ G m) ∪ G m))).trans
      (measureReal_union_le _ _)
    exact fun _ h => or_iff_not_imp_right.mpr fun hh => ⟨h,hh⟩
  have hu : P.real A/2 ≤ P.real (G m) := by linarith
  have hl := hu.trans (C.rare_on P m (C.common P c m) (exp_pos (-(b*m))).le)
  rwa [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hl

end
end Astra.Stationary.Code
