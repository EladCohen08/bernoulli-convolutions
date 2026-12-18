import Astra.Density.Necessity

/-!
# Fourier transform of the Bernoulli convolution

`charFun ν t = ∏_k ((1-p) + p e^{i t λ^k})` (as a limit of finite products), and every finite
subproduct bounds `‖charFun ν t‖`. A factor with `‖t λ^k/(2π)‖_ℤ ≥ δ` has modulus at most
`√(1 - 16 p (1-p) δ²)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Complex
open scoped ENNReal

namespace Astra.Density

variable {lam p : ℝ}

/-- One Fourier factor. -/
noncomputable def fac (p θ : ℝ) : ℂ := (1 - p : ℝ) + (p : ℝ) * Complex.exp (θ * I)

lemma integral_bit_complex (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℂ) :
    ∫ b, f b ∂bitMeasure p = (p : ℂ) * f true + (1 - p : ℂ) * f false := by
  rw [bitMeasure, integral_bernoulliMeasure, Set.projIcc_of_mem _ ⟨hp0, hp1⟩]
  simp [Complex.real_smul]

lemma integral_bits_eval_complex (f : Bool → ℂ) (i : ℕ) :
    ∫ ω, f (ω i) ∂bitsMeasure p = ∫ b, f b ∂bitMeasure p := by
  rw [← map_bits_eval (p := p) i, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

/-- Partial sums. -/
noncomputable def partSum (lam : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, lam ^ k * dig (ω k)

lemma measurable_term (lam : ℝ) (k : ℕ) : Measurable (fun ω : ℕ → Bool => lam ^ k * dig (ω k)) :=
  (measurable_of_countable (fun b : Bool => lam ^ k * dig b)).comp (measurable_pi_apply k)

/-- **Finite product formula.** -/
lemma charFun_partSum (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (t : ℝ) :
    charFun ((bitsMeasure p).map (partSum lam n)) t =
      ∏ k ∈ Finset.range n, fac p (t * lam ^ k) := by
  set X : ℕ → (ℕ → Bool) → ℝ := fun k ω => lam ^ k * dig (ω k)
  have hX : iIndepFun X (bitsMeasure p) :=
    iIndepFun_infinitePi (fun k => measurable_of_countable (fun b : Bool => lam ^ k * dig b))
  have h := iIndepFun.charFun_map_fun_finsetSum_eq_prod (E := ℝ) (s := Finset.range n) (X := X)
    (P := bitsMeasure p) (fun k _ => (measurable_term lam k).aemeasurable)
    (iIndepFun_iff_finset.1 hX (Finset.range n))
  have hps : partSum lam n = fun ω => ∑ k ∈ Finset.range n, X k ω := rfl
  rw [hps, h, Finset.prod_apply]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [charFun_apply_real, integral_map (measurable_term lam k).aemeasurable
    (by fun_prop)]
  rw [integral_bits_eval_complex (fun b => Complex.exp (t * (lam ^ k * dig b : ℝ) * I)) k,
    integral_bit_complex hp0 hp1]
  simp [fac, dig]
  ring

/-- The characteristic function of the Bernoulli convolution is the limit of finite products. -/
lemma tendsto_prod_charFun (h0 : 0 ≤ lam) (h1 : lam < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∏ k ∈ Finset.range n, fac p (t * lam ^ k)) atTop
      (𝓝 (charFun (bernoulliConv lam p) t)) := by
  have hmeas := measurable_bcSum h0 h1
  have hpart : ∀ n, Measurable (partSum lam n) := fun n =>
    Finset.measurable_sum _ (fun k _ => measurable_term lam k)
  have hfun : (fun n => ∏ k ∈ Finset.range n, fac p (t * lam ^ k)) =
      fun n => ∫ ω, Complex.exp (t * partSum lam n ω * I) ∂bitsMeasure p := by
    funext n
    rw [← charFun_partSum (lam := lam) hp0 hp1, charFun_apply_real,
      integral_map (hpart n).aemeasurable (by fun_prop)]
  rw [hfun, charFun_apply_real, bernoulliConv, integral_map hmeas.aemeasurable (by fun_prop)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * I)).comp_aestronglyMeasurable
      (hpart n).aestronglyMeasurable
  · rw [show (t : ℂ) * (partSum lam n ω : ℂ) * I = ((t * partSum lam n ω : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · have hs := (summable_term h0 h1 ω).hasSum.tendsto_sum_nat
    exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * I)).tendsto _).comp hs

lemma norm_fac_le_one (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) : ‖fac p θ‖ ≤ 1 := by
  unfold fac
  calc ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (θ * I)‖
      ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp (θ * I)‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp0]
      ring

/-- Any finite set of factors bounds the characteristic function. -/
lemma norm_charFun_le_prod (h0 : 0 ≤ lam) (h1 : lam < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ)
    (S : Finset ℕ) :
    ‖charFun (bernoulliConv lam p) t‖ ≤ ∏ k ∈ S, ‖fac p (t * lam ^ k)‖ := by
  have hlim := (tendsto_prod_charFun h0 h1 hp0 hp1 t).norm
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨S.sup id + 1, fun n hn => ?_⟩
  have hsub : S ⊆ Finset.range n := fun k hk => by
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    exact Finset.mem_range.2 (by omega)
  rw [norm_prod, ← Finset.prod_sdiff hsub]
  calc (∏ k ∈ Finset.range n \ S, ‖fac p (t * lam ^ k)‖) * ∏ k ∈ S, ‖fac p (t * lam ^ k)‖
      ≤ 1 * ∏ k ∈ S, ‖fac p (t * lam ^ k)‖ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_fac_le_one hp0 hp1 _)
    _ = _ := one_mul _


lemma sq_norm_fac (p θ : ℝ) : ‖fac p θ‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (fac p θ).re = (1 - p) + p * Real.cos θ := by
    simp [fac, Complex.exp_ofReal_mul_I_re]
  have him : (fac p θ).im = p * Real.sin θ := by
    simp [fac, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination p ^ 2 * this

/-- Distance to the nearest integer. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - round x|

lemma distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  unfold distZ
  apply le_antisymm
  · have := round_le (-x) (-round x)
    rw [show -x - ((-round x : ℤ) : ℝ) = -(x - round x) by push_cast; ring, abs_neg] at this
    exact this
  · have := round_le x (-round (-x))
    rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - round (-x)) by push_cast; ring, abs_neg] at this
    exact this

/-- Jordan-type lower bound: `1 - cos(2πx) ≥ 8 ‖x‖_ℤ²`. -/
lemma one_sub_cos_ge (x : ℝ) : 8 * distZ x ^ 2 ≤ 1 - Real.cos (2 * π * x) := by
  set d := x - round x with hd
  have habs : |2 * π * d| = 2 * π * |d| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hcos : Real.cos (2 * π * x) = Real.cos (2 * π * |d|) := by
    rw [← habs, Real.cos_abs, hd, show 2 * π * (x - round x) = 2 * π * x - (round x : ℤ) * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi]
  have hd0 : 0 ≤ |d| := abs_nonneg _
  have hd1 : |d| ≤ 1 / 2 := abs_sub_round x
  have hsin : 2 * |d| ≤ Real.sin (π * |d|) := by
    have := Real.mul_le_sin (x := π * |d|) (by positivity) (by nlinarith [Real.pi_pos])
    rw [show 2 / π * (π * |d|) = 2 * |d| by field_simp] at this
    exact this
  have hc2 : Real.cos (2 * π * |d|) = 1 - 2 * Real.sin (π * |d|) ^ 2 := by
    rw [show 2 * π * |d| = 2 * (π * |d|) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos, hc2]
  unfold distZ
  rw [← hd]
  have : 0 ≤ 2 * |d| := by positivity
  nlinarith [hsin, sq_abs d]

lemma sq_norm_fac_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x δ : ℝ) (hδ : 0 ≤ δ) (hx : δ ≤ distZ x) :
    ‖fac p (2 * π * x)‖ ^ 2 ≤ 1 - 16 * p * (1 - p) * δ ^ 2 := by
  rw [sq_norm_fac]
  have h1 := one_sub_cos_ge x
  have h2 : δ ^ 2 ≤ distZ x ^ 2 := pow_le_pow_left₀ hδ hx 2
  have h3 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  nlinarith

/-- **Counting bound.** If `S` is a finite set of indices `k` with `‖u λ^k‖_ℤ ≥ δ`, then
`‖ν̂(2π u)‖² ≤ (1 - 16 p (1-p) δ²)^{|S|}`. -/
lemma sq_norm_charFun_le (h0 : 0 ≤ lam) (h1 : lam < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u δ : ℝ) (hδ : 0 ≤ δ) (S : Finset ℕ) (hS : ∀ k ∈ S, δ ≤ distZ (u * lam ^ k)) :
    ‖charFun (bernoulliConv lam p) (2 * π * u)‖ ^ 2 ≤
      (1 - 16 * p * (1 - p) * δ ^ 2) ^ S.card := by
  have h := norm_charFun_le_prod h0 h1 hp0 hp1 (2 * π * u) S
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine h'.trans ?_
  rw [← Finset.prod_pow, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k hk => ?_)
  rw [show 2 * π * u * lam ^ k = 2 * π * (u * lam ^ k) by ring]
  exact sq_norm_fac_le hp0 hp1 _ δ hδ (hS k hk)

end Astra.Density
