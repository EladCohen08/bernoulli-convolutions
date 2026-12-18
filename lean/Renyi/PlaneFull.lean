import Renyi.PlaneSplit

/-! # Spectrum and local dimensions for a purely imaginary contraction -/
open Real Filter MeasureTheory Topology
open Complex (I)
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {ρ : ℝ} (a : ℂ) {b : ℂ}

lemma axis_real (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    Low.AllOrders (complexLaw p (fun i => (d i:ℂ)) (ρ*I))
      (fun q => 2 * transform (profile p d (-(ρ^2))) (log (ρ^2)⁻¹) q) := by
  have hp := sq_pos_of_ne_zero h
  have hl := neg_ne_zero.mpr hp.ne'
  have hu' : |-(ρ^2)| < 1 := by rwa [abs_neg,abs_of_pos hp]
  have : IsProbabilityMeasure (distribution p d (-(ρ^2))) := by unfold distribution; infer_instance
  have hs := (full p d hl hu').2
  rw [abs_neg,abs_of_pos hp] at hs
  rw [split_law p d hu]
  exact hs.prod_self.map (by unfold Planar.plane; fun_prop) (by positivity) (by positivity)
    (Planar.plane_inv_lip h) (Planar.plane_lip ρ)

lemma axis_all (hb : b ≠ 0) (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    Low.AllOrders (complexLaw p (fun i => a+b*(d i:ℂ)) (ρ*I))
      (fun q => 2 * transform (profile p d (-(ρ^2))) (log (ρ^2)⁻¹) q) := by
  have hz : ‖(ρ:ℂ)*I‖ < 1 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [sq_abs ρ]
  rw [affine_complex p (fun i => (d i:ℂ)) a b hz]
  let c := a / (1-(ρ:ℂ)*I)
  have hp := norm_pos_iff.mpr hb
  have he (x y : ℂ) : dist (c+b*x) (c+b*y) = ‖b‖ * dist x y := by
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
  exact (axis_real p d h hu).map (by fun_prop) (inv_pos.mpr hp) hp
    (fun x y => by rw [he,inv_mul_cancel_left₀ hp.ne']) (fun x y => (he x y).le)

/-- The digit set lies on an arbitrary affine real line in the plane.
The normalization comes from pairing two real series with ratio -ρ². -/
theorem axis_spectrum (hb : b ≠ 0) (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    AxisFormula p d ρ a b := (axis_all p d a hb h hu).eval

theorem axis_concentration (hb : b ≠ 0) (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    Concentrates (complexLaw p (fun i => a+b*(d i:ℂ)) (ρ*I))
      (2 * min 1 (profile p d (-(ρ^2)) 1 / log (ρ^2)⁻¹)) := by
  have hc := log_pos ((one_lt_inv₀ (sq_pos_of_ne_zero h)).mpr hu)
  have H := axis_all p d a hb h hu
  rw [← transform_one _ hc]
  exact H.nearby.concentrates H.thick

theorem axis_exact (hb : b ≠ 0) (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    ExactDimensional (complexLaw p (fun i => a+b*(d i:ℂ)) (ρ*I))
      (2 * min 1 (profile p d (-(ρ^2)) 1 / log (ρ^2)⁻¹)) :=
  Low.exact_of_concentrates (axis_concentration p d a hb h hu)

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.axis_spectrum
#print axioms Astra.RandomSeries.axis_exact
#print axioms Astra.RandomSeries.axis_concentration
