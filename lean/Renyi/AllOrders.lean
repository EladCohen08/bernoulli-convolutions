import Renyi.Profile
import Renyi.Typical
import Renyi.NearOne

/-! # From finite-order estimates to a full dimension spectrum -/
open Real MeasureTheory Metric Filter Topology
open scoped ENNReal Classical
namespace Astra.Low
open RandomSeries (AtOrder transform)
open Orders (HasLqDimension)
noncomputable section

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

/-- Sufficient data for a spectrum, stable under changes of metric
and independent Cartesian squares. -/
structure AllOrders (μ : Measure X) (F : ℝ≥0∞ → ℝ) : Prop where
  thick : Thick μ
  nearby : Nearby μ (F 1)
  finite : ∀ q : ℝ, 0 ≤ q → q ≠ 1 → HasLqDimension μ q (F (ENNReal.ofReal q))
  top : Tendsto (fun q : ℝ => F (ENNReal.ofReal q)) atTop (𝓝 (F ⊤))

variable {μ : Measure X} [IsProbabilityMeasure μ] {F : ℝ≥0∞ → ℝ} {C D : ℝ}

theorem AllOrders.eval (h : AllOrders μ F) (r : ℝ≥0∞) : AtOrder μ r (F r) := by
  rcases order_cases r with rfl|rfl|⟨q,rfl,hq,he⟩
  · rw [AtOrder,ite_eq_left rfl]
    exact Orders.frostman_of_orders _ h.top
      (fun q hq => h.finite q (zero_le_one.trans hq.le) hq.ne')
  · rw [AtOrder,ite_eq_right ENNReal.one_ne_top,ite_eq_left rfl]
    exact h.nearby.information h.thick
  rw [AtOrder,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (cast_ne_one hq he),
    ENNReal.toReal_ofReal hq]
  exact dim_of_exponent he (h.finite q hq he)

theorem AllOrders.map (h : AllOrders μ F) {f : X → Y}
    (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) :
    AllOrders (μ.map f) F := by
  refine ⟨h.thick.map hf ho hd,h.nearby.map h.thick hf hc hd hi ho,?_,h.top⟩
  intro q hq he
  rcases lt_or_gt_of_ne he with hl|hl
  · exact h.thick.biLipschitz hl.le (h.finite q hq he) hf hc hd hi ho
  exact (h.finite q hq he).biLipschitz hl hf hc hd hi ho

theorem AllOrders.prod_self (h : AllOrders μ F) :
    AllOrders (μ.prod μ) (fun q => 2*F q) := by
  refine ⟨h.thick.prod h.thick,h.nearby.prod_self h.thick,?_,h.top.const_mul 2⟩
  intro q hq he
  rw [two_mul]
  have hd := h.finite q hq he
  rcases lt_or_gt_of_ne he with hl|hl
  · exact h.thick.dimension_prod h.thick hl.le hd hd
  exact hd.prod hl hd

lemma all_dirac (x : X) : AllOrders (Measure.dirac x) (fun _ => 0) := by
  have h (q : ℝ) : HasLqDimension (Measure.dirac x) q 0 := by
    rw [HasLqDimension,mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [Orders.moment,integral_dirac,measureReal_def,Measure.dirac_apply_of_mem
      (mem_closedBall_self hr.le)]
    simp
  refine ⟨?_,⟨fun b hb => ⟨2,0,by norm_num,hb,h 2⟩,
    fun b hb => ⟨1/2,0,by norm_num,by norm_num,hb,h _⟩⟩,
    fun _ _ _ => h _,tendsto_const_nhds⟩
  intro r hr
  refine ⟨1,zero_lt_one,?_⟩
  rw [ae_dirac_eq]
  change 1 ≤ (Measure.dirac x).real (closedBall x r)
  simp [measureReal_def,Measure.dirac_apply_of_mem (mem_closedBall_self hr.le)]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α) {l : ℝ}

theorem signed_all (hl : l ≠ 0) (hu : |l| < 1) :
    AllOrders (Many.law A l) (transform (rates A l) (log |l|⁻¹)) := by
  refine ⟨thick_law A hl hu,?_,?_,?_⟩
  · rw [one_identity A hl hu]
    exact signed_nearby A hl hu
  · intro q hq he
    rcases lt_or_gt_of_ne he with h|h
    · rw [low_identity A hl hu hq h]
      exact signed_dimension A hl hu hq h
    rw [high_identity A hl hu h]
    exact Orders.signed_dimension A hl hu h
  rw [top_identity A hl hu]
  refine (tendsto_const_nhds.min ((Orders.h_limit_infty A l).div_const _)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with q hq
  exact (high_identity A hl hu hq).symm

end
end Astra.Low
#print axioms Astra.Low.signed_all
