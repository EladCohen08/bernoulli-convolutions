import Renyi.MLower
import Renyi.MAmbient

/-! # Local dimension of a stationary sum with normalized digits -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary.Path
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} [IsProbabilityMeasure P]

lemma own_mass (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (x : Ω) :
    U.code.mass P n (U.code.read n x) ≤
      (U.image P).real (closedBall (U.project x) ((2*(1/(1-l)))*l^n)) := by
  rw [measureReal_def,image,Measure.map_apply U.measurable_project measurableSet_closedBall]
  refine measureReal_mono ?_ (measure_ne_top P _)
  intro y hy
  have hh := U.tail n y
  rw [show U.code.read n y = U.code.read n x from hy] at hh
  rw [Set.mem_preimage,mem_closedBall]
  linarith [U.tail n x,dist_triangle (U.project y) (U.code.read n x) (U.project x),
    dist_comm (U.project x) (U.code.read n x)]

theorem local_upper (hT : MeasurePreserving T P P) :
    ∀ᵐ x ∂P, ∀ e : ℝ, min 1 (U.code.localRate P x / (-log l)) < e →
      ∀ᶠ r in 𝓝[>] (0:ℝ), Low.exponent (U.image P) r (U.project x) < e := by
  have ha := ae_of_ae_map U.measurable_project.aemeasurable (ambient_upper (U.image P))
  filter_upwards [ha,U.code.information_limit hT,U.code.regular_ae P] with x hx hi hr e he
  rcases min_lt_iff.mp he with h|h
  · exact hx _ h
  have hp := neg_pos.mpr (log_neg U.pos U.lt)
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_iff₀ hp).mp h)
  refine upper_at_scales U.pos U.lt
    (mul_pos two_pos (one_div_pos.mpr (sub_pos.mpr U.lt))) ((div_lt_iff₀ hp).mpr ha') ?_
  filter_upwards [hi.eventually (eventually_lt_nhds ha),eventually_gt_atTop 0] with n hn hn'
  have hz := (U.code.common_iff P hn' x (hr.1 n)).mpr hn.le
  exact (Finset.mem_filter.mp hz).2.trans (U.own_mass P n x)

theorem local_dimension (hT : MeasurePreserving T P P) :
    ∀ᵐ x ∂P, Tendsto (fun r => Low.exponent (U.image P) r (U.project x))
      (𝓝[>] (0:ℝ)) (𝓝 (min 1 (U.code.localRate P x / (-log l)))) := by
  filter_upwards [U.local_lower hT,U.local_upper hT] with x h1 h2
  exact tendsto_order.mpr ⟨h1,h2⟩

end
end Astra.Stationary.Path
#print axioms Astra.Stationary.Path.local_dimension
