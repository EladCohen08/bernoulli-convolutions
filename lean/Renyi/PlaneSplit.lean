import Renyi.PlaneStatement
import Renyi.FullSpectrum

/-! # Independence of real and imaginary series for arbitrary letter laws -/
open MeasureTheory Complex Finset
open scoped Classical
namespace Astra.RandomSeries
open Planar (scatter halves plane measurable_scatter)
noncomputable section

variable {α : Type} [MeasurableSpace α] (p : Measure α) [IsProbabilityMeasure p]

def sequences := Measure.infinitePi (fun _ : ℕ => p)
instance : IsProbabilityMeasure (sequences p) := by unfold sequences; infer_instance

lemma split_sequences : (sequences p).map halves = (sequences p).prod (sequences p) := by
  let f := fun a : Fin 2 × ℕ => 2*a.2 + a.1.val
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change 2*x+i.val = 2*y+j.val at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p) hf
  have hh := Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ℕ) => p)
  rw [← h,Measure.map_map (MeasurableEquiv.curry _ _ _).measurable (by fun_prop)] at hh
  have hs : (sequences p).map (scatter 2) =
      Measure.infinitePi (fun _ : Fin 2 => sequences p) := hh
  have he := Measure.infinitePi_map_eval_prod (P := fun _ : Fin 2 => sequences p)
    (by decide : (0:Fin 2) ≠ 1)
  rw [← hs,Measure.map_map (by fun_prop) (measurable_scatter _)] at he
  exact he

variable [Fintype α] [MeasurableSingletonClass α]

instance complex_probability (d : α → ℂ) (z : ℂ) : IsProbabilityMeasure (complexLaw p d z) := by
  unfold complexLaw
  infer_instance

def expansion (d : α → ℝ) (l : ℝ) (ω : ℕ → α) := ∑' i, l^i * d (ω i)

lemma expansion_measurable (d : α → ℝ) (l : ℝ) : Measurable (expansion d l) :=
  Measurable.tsum fun i =>
    (measurable_of_countable (fun a => l^i * d a)).comp (measurable_pi_apply i)

omit [MeasurableSingletonClass α] [MeasurableSpace α] in
lemma series_summable {K : Type} [NormedField K] [CompleteSpace K] (d : α → K)
    {z : K} (hz : ‖z‖ < 1) (ω : ℕ → α) : Summable (fun i => z^i * d (ω i)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right (∑ a, ‖d a‖)) ?_
  intro i
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a => ‖d a‖)
    (fun _ _ => norm_nonneg _) (mem_univ (ω i))) (by positivity)

variable {ρ : ℝ} (d : α → ℝ)

omit [MeasurableSingletonClass α] [MeasurableSpace α] in
lemma split_point (hu : ρ^2 < 1) (ω : ℕ → α) :
    (∑' i, ((ρ:ℂ)*I)^i * (d (ω i):ℂ)) =
      plane ρ (expansion d (-(ρ^2)) (scatter 2 ω 0),
        expansion d (-(ρ^2)) (scatter 2 ω 1)) := by
  have he : ((ρ:ℂ)*I)^2 = (↑(-(ρ^2)) : ℂ) := by
    rw [mul_pow,I_sq,ofReal_neg,ofReal_pow,mul_neg_one]
  have hl : ‖-(ρ^2)‖ < 1 := by rwa [Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have ht (j : Fin 2) : HasSum (fun k : ℕ =>
      ((ρ:ℂ)*I)^(2*k) * d (scatter 2 ω j k))
      (↑(expansion d (-(ρ^2)) (scatter 2 ω j)) : ℂ) := by
    simpa only [expansion,pow_mul,he,ofReal_mul,ofReal_pow] using
      (Complex.hasSum_ofReal.mpr (series_summable d hl (scatter 2 ω j)).hasSum)
  refine HasSum.tsum_eq (HasSum.even_add_odd (f := fun i => ((ρ:ℂ)*I)^i*d (ω i)) (ht 0) ?_)
  refine ((ht 1).mul_left (ρ*I)).congr_fun fun i => ?_
  symm
  change (ρ:ℂ)*I*(((ρ:ℂ)*I)^(2*i) * d (ω (2*i+1))) =
    ((ρ:ℂ)*I)^(2*i+1)*d (ω (2*i+1))
  rw [pow_succ]
  ring

theorem split_law (hu : ρ^2 < 1) :
    complexLaw p (fun i => (d i:ℂ)) (ρ*I) =
      ((distribution p d (-(ρ^2))).prod (distribution p d (-(ρ^2)))).map (plane ρ) := by
  have hm := expansion_measurable d (-(ρ^2))
  have hi : Measurable (plane ρ) := by unfold plane; fun_prop
  have hh : Measurable (halves (α := α)) :=
    ((measurable_pi_apply 0).comp (measurable_scatter 2)).prodMk
      ((measurable_pi_apply 1).comp (measurable_scatter 2))
  rw [show distribution p d (-(ρ^2)) = (sequences p).map (expansion d (-(ρ^2))) from rfl,
    Measure.map_prod_map _ _ hm hm,← split_sequences,Measure.map_map
    (hm.prodMap hm) hh,Measure.map_map hi ((hm.prodMap hm).comp hh)]
  exact congrArg (Measure.map · (sequences p)) (funext (split_point d hu))

omit [IsProbabilityMeasure p] in
theorem affine_complex (d' : α → ℂ) (a b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    complexLaw p (fun i => a+b*d' i) z =
      (complexLaw p d' z).map (fun w => a/(1-z)+b*w) := by
  have hm : Measurable (fun ω : ℕ → α => ∑' i, z^i*d' (ω i)) :=
    Measurable.tsum fun i =>
      (measurable_of_countable (fun a => z^i * d' a)).comp (measurable_pi_apply i)
  rw [complexLaw,complexLaw,Measure.map_map (by fun_prop) hm]
  congr 1
  funext ω
  have h1 := (hasSum_geometric_of_norm_lt_one hz).mul_left a
  have h2 := (series_summable d' hz ω).hasSum.mul_left b
  simp only [Function.comp_apply,div_eq_mul_inv]
  refine HasSum.tsum_eq ?_
  exact (h1.add h2).congr_fun (fun i => by ring)

end
end Astra.RandomSeries
