import Astra.Product
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier representation of the symmetric Bernoulli convolution

The product space carries actual independent fair bits. We prove the formula
first for a finite sum, then pass to the infinite sum by dominated convergence.
-/

open Filter Finset Real MeasureTheory ProbabilityTheory
open scoped Topology
namespace Astra
noncomputable section

def fair : Measure Bool := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

def coins : Measure (ℕ → Bool) := Measure.infinitePi (fun _ => fair)

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

def signBit (b : Bool) : ℝ := if b then 1 else -1

def term (a : ℝ) (j : ℕ) (ω : ℕ → Bool) := (a ^ j)⁻¹ * signBit (ω j)

/-- The law of the signed series 1, 1/a, 1/a², ... for a > 1. -/
def signLaw (a : ℝ) : Measure ℝ := coins.map (fun ω => ∑' j, term a j ω)

theorem term_measurable (a : ℝ) (j : ℕ) : Measurable (term a j) :=
  (measurable_of_countable (fun b => (a ^ j)⁻¹ * signBit b)).comp (measurable_pi_apply j)

theorem series_measurable (a : ℝ) : Measurable (fun ω => ∑' j, term a j ω) :=
  Measurable.tsum (term_measurable a)

instance (a : ℝ) : IsProbabilityMeasure (signLaw a) :=
  (Measure.isProbabilityMeasure_map_iff (series_measurable a).aemeasurable).mpr inferInstance

theorem term_summable {a : ℝ} (ha : 1 < a) (ω : ℕ → Bool) :
    Summable fun j => term a j ω := by
  have ha0 : 0 < a := by linarith
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (inv_pos.mpr ha0).le
    (inv_lt_one_of_one_lt₀ ha))
  intro j
  have h : |signBit (ω j)| = 1 := by cases ω j <;> simp [signBit]
  simp [term, Real.norm_eq_abs, h, abs_of_pos ha0]

private theorem sign_factor (t : ℝ) :
    charFun (fair.map signBit) t = (cos t : ℂ) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable signBit).aemeasurable
    (by fun_prop), fair, integral_bernoulliMeasure, Complex.ofReal_cos]
  simp [signBit, Complex.real_smul, Complex.cos]
  ring

private theorem finite_formula (a t : ℝ) (n : ℕ) :
    ‖charFun (coins.map (fun ω => ∑ j ∈ range n, term a j ω)) (t * π)‖ =
      ∏ j ∈ range n, factor (t / a ^ j) := by
  have hind : iIndepFun (term a) coins :=
    iIndepFun_infinitePi (P := fun _ => fair)
      (X := fun (j : ℕ) b => (a ^ j)⁻¹ * signBit b) (fun _ => measurable_of_countable _)
  rw [(hind.restrict _).charFun_map_fun_finsetSum_eq_prod
    (fun j _ => (term_measurable a j).aemeasurable), Finset.prod_apply, norm_prod]
  apply prod_congr rfl
  intro j _
  have h : coins.map (fun ω => signBit (ω j)) = fair.map signBit := by
    unfold coins
    change Measure.map (signBit ∘ fun ω : ℕ → Bool => ω j) _ = _
    rw [← Measure.map_map (f := fun ω : ℕ → Bool => ω j) (g := signBit)
      (measurable_of_countable signBit) (measurable_pi_apply j),
      Measure.infinitePi_map_eval]
  unfold term
  rw [charFun_map_mul_comp (f := fun ω : ℕ → Bool => signBit (ω j))
    ((measurable_of_countable signBit).comp (measurable_pi_apply j)).aemeasurable, h, sign_factor, Complex.norm_real,
    Real.norm_eq_abs, show (a ^ j)⁻¹ * (t * π) = t / a ^ j * π by ring]
  rfl

private theorem char_limit {a : ℝ} (ha : 1 < a) (t : ℝ) :
    Tendsto (fun n => charFun (coins.map (fun ω => ∑ j ∈ range n, term a j ω)) t)
      atTop (𝓝 (charFun (signLaw a) t)) := by
  let f : ℝ → ℂ := fun x => Complex.exp (t * x * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hm (n : ℕ) : Measurable (fun ω => ∑ j ∈ range n, term a j ω) :=
    Finset.measurable_sum _ (fun i _ => term_measurable _ i)
  have hp {Y : (ℕ → Bool) → ℝ} (hY : Measurable Y) :
      charFun (coins.map Y) t = ∫ ω, f (Y ω) ∂coins := by
    rw [charFun_apply_real]
    exact integral_map hY.aemeasurable hf.aestronglyMeasurable
  unfold signLaw
  simp_rw [fun n => hp (hm n), hp (series_measurable a)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hf.measurable.comp (hm n)).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with ω
    simp [f, ← Complex.ofReal_mul]
  · filter_upwards with ω
    exact hf.continuousAt.tendsto.comp (term_summable ha ω).hasSum.tendsto_sum_nat

theorem char_norm {a : ℝ} (ha : 1 < a) (t : ℝ) :
    ‖charFun (signLaw a) (t * π)‖ = amplitude a t := by
  have h := (char_limit ha (t * π)).norm
  simp_rw [finite_formula] at h
  exact tendsto_nhds_unique h (amplitude_product ha t).tendsto_prod_nat

end
end Astra
#print axioms Astra.char_norm
