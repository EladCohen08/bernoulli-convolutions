import Renyi.PlanarSeries
import Renyi.PlanarPower

/-! # Absolute continuity and every finite density exponent on the imaginary axis -/
open MeasureTheory Complex
open scoped ENNReal
namespace Astra.Planar
noncomputable section

variable {ρ q : ℝ}

def scaleY (h : ρ ≠ 0) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1,ρ*p.2)
  invFun p := (p.1,ρ⁻¹*p.2)
  left_inv p := by simp [inv_mul_cancel_left₀ h]
  right_inv p := by simp [mul_inv_cancel_left₀ h]
  measurable_toFun := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_const.mul measurable_snd)

def chart (h : ρ ≠ 0) := (scaleY h).trans Complex.measurableEquivRealProd.symm

lemma chart_eq (h : ρ ≠ 0) : ⇑(chart h) = plane ρ := by
  funext p
  apply Complex.ext
  · change p.1 = _
    simp [plane]
  change ρ*p.2 = _
  simp [plane]

lemma chart_volume (h : ρ ≠ 0) :
    (volume.prod volume).map (chart h) = ENNReal.ofReal |ρ⁻¹| • (volume : Measure ℂ) := by
  have hs : (volume.prod volume).map (scaleY h) =
      ENNReal.ofReal |ρ⁻¹| • (volume.prod volume) := by
    have hm : Measurable (fun t : ℝ => ρ*t) := by fun_prop
    have he := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      measurable_id hm
    rw [Measure.map_id,Real.map_volume_mul_left h,Measure.prod_smul_right] at he
    exact he.symm
  have hv := Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [Measure.volume_eq_prod ℝ ℝ] at hv
  change (volume.prod volume).map (Complex.measurableEquivRealProd.symm ∘ scaleY h) = _
  rw [← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
    (scaleY h).measurable,hs,Measure.map_smul,hv]
  exact Complex.measurableEquivRealProd.symm.measurable.aemeasurable

theorem chart_ac (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ρ ≠ 0) :
    (μ.prod μ).map (plane ρ) ≪ volume ↔ μ ≪ volume := by
  have hc : ENNReal.ofReal |ρ⁻¹| ≠ 0 := (ENNReal.ofReal_pos.mpr
    (abs_pos.mpr (inv_ne_zero h))).ne'
  have he := map_ac (μ := μ.prod μ) (ν := volume.prod volume) (chart h)
  rw [chart_volume,chart_eq,diagonal_ac] at he
  rw [← he]
  exact ⟨fun ha => ha.trans (Measure.absolutelyContinuous_smul hc),
    fun ha => ha.trans Measure.smul_absolutelyContinuous⟩

def HasAreaDensityIn (μ : Measure ℂ) (q : ℝ) : Prop :=
  μ ≪ volume ∧ MemLp (fun z => (μ.rnDeriv volume z).toReal) (ENNReal.ofReal q) volume

theorem chart_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ρ ≠ 0)
    (hq : 0 < q) :
    HasAreaDensityIn ((μ.prod μ).map (plane ρ)) q ↔ Renyi.HasDensityIn μ q := by
  have hc : ENNReal.ofReal |ρ⁻¹| ≠ 0 := (ENNReal.ofReal_pos.mpr
    (abs_pos.mpr (inv_ne_zero h))).ne'
  have he := map_inLp (μ := μ.prod μ) (ν := volume.prod volume) (q := q) (chart h)
  rw [chart_volume,chart_eq,diagonal_inLp hq,scale_inLp hc ENNReal.ofReal_ne_top hq,
    inLp_iff hq,inLp_iff hq] at he
  exact he

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α)

theorem imaginary_ac (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    law A (ρ*I) ≪ volume ↔ Many.law A (-(ρ^2)) ≪ volume := by
  rw [imaginary_law A hu,chart_ac _ h]

theorem imaginary_density (h : ρ ≠ 0) (hu : ρ^2 < 1) (hq : 0 < q) :
    HasAreaDensityIn (law A (ρ*I)) q ↔ Renyi.HasDensityIn (Many.law A (-(ρ^2))) q := by
  rw [imaginary_law A hu,chart_density _ h hq]

theorem imaginary_square (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    HasAreaDensityIn (law A (ρ*I)) 2 ↔ Renyi.HasDensityIn (Many.law A (ρ^2)) 2 :=
  (imaginary_density A h hu (by norm_num)).trans
    (Square.signed_square_iff A (sq_pos_of_ne_zero h) hu)

end
end Astra.Planar
#print axioms Astra.Planar.imaginary_ac
#print axioms Astra.Planar.imaginary_density
#print axioms Astra.Planar.imaginary_square
