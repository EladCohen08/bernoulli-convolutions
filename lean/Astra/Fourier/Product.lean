import Mathlib

/-!
# The fair Bernoulli convolution and its Fourier product

`bernoulliConv α` is the law of `∑_{j ≥ 0} ± α^{-j}` with independent fair signs, built as the
push-forward of the infinite product of fair coins.  We prove that its characteristic function
(Mathlib's `charFun`, convention `∫ exp(i λ x) dμ`) is the limit of the partial cosine products,
and hence is bounded in absolute value by every finite partial product.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped ENNReal

namespace Astra.Fourier

/-- The fair coin on `Bool`. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul]
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The sign attached to a coin outcome. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The random sum `∑ ± α^{-j}`. -/
def bernSum (α : ℝ) (ω : ℕ → Bool) : ℝ := ∑' j, sgn (ω j) * α⁻¹ ^ j

/-- Its partial sums. -/
def bernPartial (α : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ j ∈ Finset.range n, sgn (ω j) * α⁻¹ ^ j

/-- The coin-flip product measure. -/
def coins : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The fair Bernoulli convolution with parameter `α`. -/
def bernoulliConv (α : ℝ) : Measure ℝ := coins.map (bernSum α)

lemma summable_bern {α : ℝ} (hα : 1 < α) (ω : ℕ → Bool) :
    Summable (fun j => sgn (ω j) * α⁻¹ ^ j) := by
  have h0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg h0 _)]

lemma tendsto_bernPartial {α : ℝ} (hα : 1 < α) (ω : ℕ → Bool) :
    Tendsto (fun n => bernPartial α n ω) atTop (𝓝 (bernSum α ω)) :=
  (summable_bern hα ω).hasSum.tendsto_sum_nat

lemma measurable_bernPartial (α : ℝ) (n : ℕ) : Measurable (bernPartial α n) := by
  unfold bernPartial
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_of_countable sgn |>.comp (measurable_pi_apply j)).mul_const _

lemma measurable_bernSum {α : ℝ} (hα : 1 < α) : Measurable (bernSum α) :=
  measurable_of_tendsto_metrizable (fun n => measurable_bernPartial α n)
    (tendsto_pi_nhds.mpr (fun ω => tendsto_bernPartial hα ω))

lemma integral_coin_exp (θ : ℝ) :
    ∫ b, cexp (((sgn b * θ : ℝ) : ℂ) * I) ∂coin = (Real.cos θ : ℂ) := by
  simp only [coin]
  rw [integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac]
  · simp only [sgn, ite_true, one_mul, Bool.false_eq_true, ite_false,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ofReal_neg, neg_mul]
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [real_smul]
    push_cast
    ring_nf
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)

/-- The characteristic function of a partial sum is the partial cosine product. -/
lemma integral_exp_bernPartial (α t : ℝ) (n : ℕ) :
    ∫ ω, cexp (((t * bernPartial α n ω : ℝ) : ℂ) * I) ∂coins =
      ∏ j ∈ Finset.range n, (Real.cos (t * α⁻¹ ^ j) : ℂ) := by
  set I' : Finset ℕ := Finset.range n
  have hfac : (fun ω : ℕ → Bool => cexp (((t * bernPartial α n ω : ℝ) : ℂ) * I)) =
      (fun x : I' → Bool => ∏ j : I', cexp (((sgn (x j) * (t * α⁻¹ ^ (j : ℕ)) : ℝ) : ℂ) * I))
        ∘ I'.restrict := by
    funext ω
    simp only [Function.comp, Finset.restrict, bernPartial]
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_coe_sort I']
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  set g : (I' → Bool) → ℂ :=
    fun x => ∏ j : I', cexp (((sgn (x j) * (t * α⁻¹ ^ (j : ℕ)) : ℝ) : ℂ) * I) with hg
  have hm : Measurable (I'.restrict (π := fun _ : ℕ => Bool)) := Finset.measurable_restrict _
  rw [hfac, show ∫ ω, (g ∘ I'.restrict) ω ∂coins = ∫ x, g x ∂(coins.map I'.restrict) from
    (integral_map hm.aemeasurable (by fun_prop)).symm, coins, Measure.infinitePi_map_restrict, hg]
  simp only
  rw [integral_fintype_prod_eq_prod (fun (j : I') (b : Bool) =>
    cexp (((sgn b * (t * α⁻¹ ^ (j : ℕ)) : ℝ) : ℂ) * I))]
  simp_rw [integral_coin_exp]
  rw [Finset.prod_coe_sort I' (fun j => (Real.cos (t * α⁻¹ ^ j) : ℂ))]

/-- The characteristic function is the limit of the partial cosine products. -/
theorem tendsto_cos_prod_charFun {α : ℝ} (hα : 1 < α) (t : ℝ) :
    Tendsto (fun n => ∏ j ∈ Finset.range n, (Real.cos (t * α⁻¹ ^ j) : ℂ)) atTop
      (𝓝 (charFun (bernoulliConv α) t)) := by
  have hmeas := measurable_bernSum hα
  rw [charFun_apply_real, bernoulliConv, integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [← integral_exp_bernPartial α t]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ (fun ω => ?_)) (ae_of_all _ (fun ω => ?_))
  · exact (Measurable.aestronglyMeasurable (by
      have := measurable_bernPartial α n
      fun_prop))
  · rw [Complex.norm_exp_ofReal_mul_I]
  · have h := tendsto_bernPartial hα ω
    have : Tendsto (fun n => ((t * bernPartial α n ω : ℝ) : ℂ) * I) atTop
        (𝓝 (((t * bernSum α ω : ℝ) : ℂ) * I)) := by
      refine Tendsto.mul_const _ ?_
      exact (continuous_ofReal.tendsto _).comp (h.const_mul t)
    have h2 := (Complex.continuous_exp.tendsto _).comp this
    convert h2 using 2 <;> simp only [Function.comp_apply, Complex.ofReal_mul]

/-- `|μ̂(t)| ≤ ∏_{j<n} |cos(t α^{-j})|` for every `n`. -/
theorem norm_charFun_le_prod {α : ℝ} (hα : 1 < α) (t : ℝ) (n : ℕ) :
    ‖charFun (bernoulliConv α) t‖ ≤ ∏ j ∈ Finset.range n, |Real.cos (t * α⁻¹ ^ j)| := by
  have h := (tendsto_cos_prod_charFun hα t).norm
  refine le_of_tendsto h (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
  rw [norm_prod]
  simp_rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.prod_range_mul_prod_Ico _ hm]
  refine mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ?_
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

end Astra.Fourier
