import Renyi.Moments

/-! # Power integrals of measures under changes of coordinates

The reference measure need not be finite. We retain the normalizing
factor so that the formulas give values as well as membership.
-/
open MeasureTheory Filter
open scoped ENNReal
namespace Astra.Planar
noncomputable section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {q : ℝ}

def power (μ ν : Measure X) (q : ℝ) := ∫⁻ x, (μ.rnDeriv ν x) ^ q ∂ν

def InLp (μ ν : Measure X) (q : ℝ) : Prop := μ ≪ ν ∧ power μ ν q ≠ ∞

theorem inLp_iff [IsFiniteMeasure μ] [SigmaFinite ν] (hq : 0 < q) :
    InLp μ ν q ↔ μ ≪ ν ∧ MemLp (fun x => (μ.rnDeriv ν x).toReal)
      (ENNReal.ofReal q) ν := by
  have hm := μ.measurable_rnDeriv ν
  have ht : ∀ᵐ x ∂ν, (μ.rnDeriv ν x)^q ≠ ∞ := by
    filter_upwards [μ.rnDeriv_lt_top ν] with x h
    exact ENNReal.rpow_ne_top_of_nonneg hq.le h.ne
  rw [InLp,power,← integrable_toReal_iff (hm.pow_const q).aemeasurable ht,
    ← integrable_norm_rpow_iff hm.ennreal_toReal.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_rpow,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.toReal_ofReal hq.le]

theorem map_power [SigmaFinite μ] [SigmaFinite ν] (e : X ≃ᵐ Y) (q : ℝ) :
    power (μ.map e) (ν.map e) q = power μ ν q := by
  rw [power,lintegral_map (((μ.map e).measurable_rnDeriv (ν.map e)).pow_const q) e.measurable]
  apply lintegral_congr_ae
  filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x h
  exact congrArg (· ^ q) h

theorem map_ac (e : X ≃ᵐ Y) : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
  refine ⟨fun h => ?_, fun h => h.map e.measurable⟩
  simpa only [Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self,Measure.map_id] using h.map e.symm.measurable

theorem map_inLp [SigmaFinite μ] [SigmaFinite ν] (e : X ≃ᵐ Y) :
    InLp (μ.map e) (ν.map e) q ↔ InLp μ ν q := by
  rw [InLp,InLp,map_power,map_ac]

variable [IsFiniteMeasure μ] [SigmaFinite ν] {c : ℝ≥0∞}

theorem scale_power (hc : c ≠ 0) (ht : c ≠ ∞) (hq : 0 < q) :
    power μ (c • ν) q = c * ((c⁻¹)^q * power μ ν q) := by
  rw [power,lintegral_smul_measure,power,← lintegral_const_mul _
    ((μ.measurable_rnDeriv ν).pow_const q)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [μ.rnDeriv_smul_right_of_ne_top ν hc ht] with x h
  rw [h,Pi.smul_apply,smul_eq_mul,ENNReal.mul_rpow_of_nonneg _ _ hq.le]

theorem scale_inLp (hc : c ≠ 0) (ht : c ≠ ∞) (hq : 0 < q) :
    InLp μ (c • ν) q ↔ InLp μ ν q := by
  have ha : μ ≪ c • ν ↔ μ ≪ ν :=
    ⟨fun h => h.trans Measure.smul_absolutelyContinuous,fun h =>
      h.trans (Measure.absolutelyContinuous_smul hc)⟩
  have hp : (c⁻¹)^q ≠ 0 :=
    fun h => by
      rw [ENNReal.rpow_eq_zero_iff] at h
      exact h.elim (fun e => ENNReal.inv_ne_zero.mpr ht e.1) (fun e => hq.not_gt e.2)
  have hf : (c⁻¹)^q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.inv_ne_top.mpr hc)
  rw [InLp,InLp,ha,scale_power hc ht hq]
  simp only [ne_eq,ENNReal.mul_eq_top,hc,ht,hp,hf,not_false_eq_true,true_and,false_and,or_false]

theorem diagonal_power (h : μ ≪ ν) (hq : 0 < q) :
    power (μ.prod μ) (ν.prod ν) q = power μ ν q * power μ ν q := by
  have hm := μ.measurable_rnDeriv ν
  have hh : (μ.prod μ).rnDeriv (ν.prod ν) =ᵐ[ν.prod ν]
      fun x => μ.rnDeriv ν x.1 * μ.rnDeriv ν x.2 := by
    have he := prod_withDensity (μ := ν) (ν := ν) hm hm
    rw [Measure.withDensity_rnDeriv_eq _ _ h] at he
    rw [he]
    exact Measure.rnDeriv_withDensity _ ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
  unfold power
  rw [← lintegral_prod_mul (hm.pow_const q).aemeasurable (hm.pow_const q).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hh] with x hx
  rw [hx,ENNReal.mul_rpow_of_nonneg _ _ hq.le]

omit [SigmaFinite ν] in
lemma diagonal_ac [IsProbabilityMeasure μ] [SFinite ν] :
    μ.prod μ ≪ ν.prod ν ↔ μ ≪ ν := by
  refine ⟨fun h S hs => ?_,fun h => h.prod h⟩
  have h1 : (ν.prod ν) (S ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod,hs,zero_mul]
  simpa only [Measure.prod_prod,measure_univ,mul_one] using h h1

omit [IsFiniteMeasure μ] in
theorem diagonal_inLp [IsProbabilityMeasure μ] (hq : 0 < q) :
    InLp (μ.prod μ) (ν.prod ν) q ↔ InLp μ ν q := by
  rw [InLp,InLp,diagonal_ac]
  refine and_congr_right fun h => ?_
  rw [diagonal_power h hq]
  refine ⟨fun h' e => h' ?_,fun h' => ENNReal.mul_ne_top h' h'⟩
  rw [e,ENNReal.top_mul_top]

end
end Astra.Planar
