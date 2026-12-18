import Renyi.YClassification

/-! # Affine invariance of density integrability -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open Renyi
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c b q : ℝ}

lemma affine_eq (hb : 0 < b) (ha : μ ≪ volume) (c : ℝ) :
    (fun x => 1/b * density μ ((x-c)/b)) =ᵐ[volume]
      density (μ.map (fun x => c+b*x)) := by
  have h := Many.ac_affine hb c ha
  let ν := μ.map (fun x => c+b*x)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (fun x => 1/b * density μ ((x-c)/b)) :=
    (((density_int μ).comp_div hb.ne').comp_sub_right c).const_mul _
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hi.integrableOn) (fun _ _ _ => (density_int ν).integrableOn)
  intro s hs _
  let F : ℝ → ℝ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have he (f : ℝ → ℝ) : (∫ x, f x * F x) = ∫ x in s, f x := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ s <;> simp [F,hx])
  rw [← he,← he,Renyi.transform_test _ _ _ _ hb]
  simp only [Renyi.density,one_mul,ν]
  rw [integral_toReal_rnDeriv_mul ha,integral_toReal_rnDeriv_mul h,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

lemma affine_mem (hb : 0 < b) (c : ℝ) (hq : 0 < q) (hf : HasDensityIn μ q) :
    HasDensityIn (μ.map (fun x => c+b*x)) q := by
  let ν := μ.map (fun x => c+b*x)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  refine ⟨Many.ac_affine hb c hf.1,(mem_power_iff ν hq).mpr ?_⟩
  have hi := (((density_power hq hf).comp_div hb.ne').comp_sub_right c).const_mul ((1/b)^q)
  apply hi.congr
  filter_upwards [affine_eq hb hf.1 c] with x hx
  rw [← hx,Real.mul_rpow (by positivity) (density_nn _ _)]

lemma affine_iff (hb : 0 < b) (c : ℝ) (hq : 0 < q) :
    HasDensityIn (μ.map (fun x => c+b*x)) q ↔ HasDensityIn μ q := by
  refine ⟨fun h => ?_,affine_mem hb c hq⟩
  have : IsProbabilityMeasure (μ.map (fun x => c+b*x)) := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have he := affine_mem (inv_pos.mpr hb) (-c/b) hq h
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun x => -c/b+b⁻¹*x) ∘ (fun x => c+b*x)) = id by
      funext x; simp only [Function.comp_apply,id_eq];field_simp;ring,Measure.map_id] at he
  exact he

end
end Astra.Oriented
