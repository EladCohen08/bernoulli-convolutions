import Many.Law

/-! # Fourier product for finite alphabets -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open Complex (I)
namespace Astra.Many
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

def factor (θ : ℝ) : ℂ :=
  ∑ i, (A.p i : ℂ) * Complex.exp (((θ * A.d i : ℝ):ℂ) * I)

lemma factor_bound (θ : ℝ) : ‖factor A θ‖ ≤ 1 := by
  unfold factor
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,mul_one,
    Real.norm_of_nonneg (A.pos _).le,A.total,le_refl]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
lemma map_eval (i : ℕ) : (seqLaw A).map (fun ω => ω i) = letterLaw A :=
  Measure.infinitePi_map_eval (fun _ : ℕ => letterLaw A) i

lemma expect (f : α → ℂ) (i : ℕ) :
    (∫ ω, f (ω i) ∂seqLaw A) = ∑ b, (A.p b : ℂ) * f b := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,map_eval,integral_fintype Integrable.of_finite]
  simp only [measureReal_def,single,ENNReal.toReal_ofReal (A.pos _).le,Complex.real_smul]

lemma charFun_partSum (n : ℕ) (t : ℝ) :
    charFun ((seqLaw A).map (partialSum A lam n)) t =
      ∏ k ∈ Finset.range n, factor A (t * lam ^ k) := by
  set X : ℕ → (ℕ → α) → ℝ := fun k ω => lam ^ k * A.d (ω k)
  have hX : iIndepFun X (seqLaw A) :=
    iIndepFun_infinitePi (fun k => measurable_of_countable (fun b : α => lam ^ k * A.d b))
  have h := iIndepFun.charFun_map_fun_finsetSum_eq_prod (E := ℝ) (s := Finset.range n) (X := X)
    (P := seqLaw A) (fun k _ => (measurable_term A lam k).aemeasurable)
    (iIndepFun_iff_finset.1 hX (Finset.range n))
  have hps : partialSum A lam n = fun ω => ∑ k ∈ Finset.range n, X k ω := rfl
  rw [hps, h, Finset.prod_apply]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [charFun_apply_real, integral_map (measurable_term A lam k).aemeasurable
    (by fun_prop)]
  rw [expect A (fun b => Complex.exp (t * (lam ^ k * A.d b : ℝ) * I)) k]
  simp [factor,mul_assoc]

lemma tendsto_prod_charFun (h0 : 0 ≤ lam) (h1 : lam < 1) (t : ℝ) :
    Tendsto (fun n => ∏ k ∈ Finset.range n, factor A (t * lam ^ k)) atTop
      (𝓝 (charFun (law A lam) t)) := by
  have hmeas := measurable_series A lam
  have hpart : ∀ n, Measurable (partialSum A lam n) := fun n =>
    Finset.measurable_sum _ (fun k _ => measurable_term A lam k)
  have hfun : (fun n => ∏ k ∈ Finset.range n, factor A (t * lam ^ k)) =
      fun n => ∫ ω, Complex.exp (t * partialSum A lam n ω * I) ∂seqLaw A := by
    funext n
    rw [← charFun_partSum A (lam := lam) , charFun_apply_real,
      integral_map (hpart n).aemeasurable (by fun_prop)]
  rw [hfun, charFun_apply_real, law, integral_map hmeas.aemeasurable (by fun_prop)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * I)).comp_aestronglyMeasurable
      (hpart n).aestronglyMeasurable
  · rw [show (t : ℂ) * (partialSum A lam n ω : ℂ) * I = ((t * partialSum A lam n ω : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · have hs := (summable_term A h0 h1 ω).hasSum.tendsto_sum_nat
    exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * I)).tendsto _).comp hs

lemma norm_charFun_le_prod (h0 : 0 ≤ lam) (h1 : lam < 1) (t : ℝ)
    (S : Finset ℕ) :
    ‖charFun (law A lam) t‖ ≤ ∏ k ∈ S, ‖factor A (t * lam ^ k)‖ := by
  have hlim := (tendsto_prod_charFun A h0 h1 t).norm
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨S.sup id + 1, fun n hn => ?_⟩
  have hsub : S ⊆ Finset.range n := fun k hk => by
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    exact Finset.mem_range.2 (by omega)
  rw [norm_prod, ← Finset.prod_sdiff hsub]
  calc (∏ k ∈ Finset.range n \ S, ‖factor A (t * lam ^ k)‖) * ∏ k ∈ S, ‖factor A (t * lam ^ k)‖
      ≤ 1 * ∏ k ∈ S, ‖factor A (t * lam ^ k)‖ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => factor_bound A _)
    _ = _ := one_mul _



end
end Astra.Many
#print axioms Astra.Many.norm_charFun_le_prod
