import Renyi.MFUnique

/-! # The uniform product on separated choices -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
namespace Scheme

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ} (C : Scheme A l a b)

def uniform (i : ℕ) : Measure ↥(C.S i) := Measure.uniformOfFinset univ

instance uniform_probability (i : ℕ) : IsProbabilityMeasure (C.uniform i) := by
  constructor
  rw [uniform,Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,filter_true,card_univ,Fintype.card_coe]
  have hp := Finset.card_pos.mpr (C.nonempty i)
  exact ENNReal.div_self (by positivity) (by finiteness)

def product : Measure C.Path := Measure.infinitePi C.uniform

instance product_probability : IsProbabilityMeasure C.product := by
  unfold product
  infer_instance

def projected := C.product.map C.point

instance projected_probability : IsProbabilityMeasure C.projected := by
  constructor
  rw [projected,Measure.map_apply C.measurable_point MeasurableSet.univ,Set.preimage_univ,measure_univ]

def cylinder (k : ℕ) (ω : C.Path) : Set C.Path :=
  Set.pi (range k : Set ℕ) fun i => {ω i}

lemma cylinder_mass (k : ℕ) (ω : C.Path) :
    C.product.real (C.cylinder k ω) ≤ exp (-(b*C.start k-C.loss k)) := by
  rw [measureReal_def,product,cylinder,Measure.infinitePi_pi _
    (fun i _ => measurableSet_singleton _), ENNReal.toReal_prod]
  have he : -(b*(C.start k:ℝ)-C.loss k) =
      ∑ i ∈ range k, -((b-C.slack i)*(C.len i:ℝ)) := by
    simp only [start,loss,Nat.cast_sum,mul_sum,sub_mul,sum_sub_distrib,sum_neg_distrib]
  rw [he,exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) ?_
  intro i _
  rw [uniform,Measure.uniformOfFinset_apply_singleton,ite_eq_left (mem_univ _),
    card_univ,Fintype.card_coe, ENNReal.toReal_inv,ENNReal.toReal_natCast,exp_neg]
  exact inv_anti₀ (exp_pos _) (C.family i).count

lemma upper_ball (hl : 0 < l) (hu : l < 1) (k : ℕ) (x : ℝ) {r : ℝ}
    (hr : r ≤ C.scale k) :
    C.projected.real (closedBall x r) ≤ exp (-(b*C.start k-C.loss k)) := by
  rw [measureReal_def,projected,Measure.map_apply C.measurable_point measurableSet_closedBall]
  let E := C.point ⁻¹' closedBall x r
  change C.product.real E ≤ _
  rcases E.eq_empty_or_nonempty with he | ⟨ω,hω⟩
  · simpa only [he,measureReal_empty] using (exp_pos (-(b*C.start k-C.loss k))).le
  apply le_trans _ (C.cylinder_mass k ω)
  refine measureReal_mono ?_
  intro ξ hξ i hi
  exact C.agree hl hu k (ω := ξ) (ξ := ω)
    (by linarith [dist_triangle_right (C.point ξ) (C.point ω) x,
      mem_closedBall.mp (show C.point ξ ∈ closedBall x r from hξ),
      mem_closedBall.mp (show C.point ω ∈ closedBall x r from hω)]) i (mem_range.mp hi)

end Scheme

end
end Astra.Multifractal
