import Astra.Roots
import Astra.Fourier.Defs

/-! # Connecting the arithmetic paper to the classification

The arithmetic development uses radian frequencies. The classification uses
characters exp(iπtx). The two independently constructed laws have the same
absolute transform after this change of scale.
-/

open Real Filter MeasureTheory Polynomial
namespace Astra

theorem radian_product {a : ℝ} (ha : 1 < a) (t : ℝ) :
    ‖charFun (Fourier.bernoulliConv a) (t * π)‖ = amplitude a t := by
  have h := (Fourier.tendsto_cos_prod_charFun ha (t * π)).norm
  apply tendsto_nhds_unique h
  refine (amplitude_product ha t).tendsto_prod_nat.congr fun n => ?_
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, factor, inv_pow,
    show t / a ^ j * π = t * π * (a ^ j)⁻¹ by ring]

theorem fast_of_radian {a : ℝ} (ha : 1 < a)
    (h : RapidLog fun t => ‖charFun (Fourier.bernoulliConv a) t‖) : FastDecay a := by
  apply (fast_iff_product ha).mpr
  intro A hA
  obtain ⟨R, hR⟩ := h A hA
  refine ⟨max R 2, fun t ht => ?_⟩
  have ht' : 2 ≤ |t| := (le_max_right _ _).trans ht
  have ht0 : 0 < |t| := by linarith
  have ht1 : |t| ≤ |t * π| := by
    rw [abs_mul, abs_of_pos pi_pos]
    exact le_mul_of_one_le_right ht0.le (by linarith [pi_gt_three])
  rw [← radian_product ha]
  refine (hR _ (((le_max_left _ _).trans ht).trans ht1)).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
    (Real.log_le_log ht0 ht1) (neg_nonpos.mpr hA.le)

theorem border_of_generic {a : ℝ} (h : Fourier.FourierGeneric a) :
    Fourier.FourierBorder a := by
  obtain ⟨c, hc, R, hR⟩ := h
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 1)
  refine ⟨c, hc, max R B, fun t h => (hR t ((le_max_left _ _).trans h)).trans ?_⟩
  have hlog : 1 ≤ log (log (log |t|)) := hB _ ((le_max_right _ _).trans h)
  rw [Real.exp_le_exp, div_pow]
  exact mul_le_mul_of_nonpos_left (div_le_self (sq_nonneg _) (one_le_pow₀ hlog))
    (neg_nonpos.mpr hc.le)

theorem classification_of_fourier (h : Fourier.Target) : NonSalemClassification := by
  intro p a hir hp ha hz hb
  constructor
  · intro hf
    exact or_iff_not_imp_right.mpr fun h hi => pisot_obstruction ha hz hi h hf
  · rintro (hi | rfl)
    · have he : aeval a p = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_zero]
        change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval a p) = 0
        rw [← aeval_algHom_apply]
        exact (mem_aroots.mp hz).2
      have hg : Fourier.AlgBase a p := ⟨ha, hir, hp, he, mahler_gap ha hp hz hi hb⟩
      apply fast_of_radian ha
      apply rapid_of_slow
      rcases eq_or_ne (Fourier.mahler p) (a ^ 2) with h' | h'
      · exact (h a p hg).2 h'
      · exact border_of_generic ((h a p hg).1 h')
    · exact dyadic_fast

end Astra
#print axioms Astra.radian_product
#print axioms Astra.classification_of_fourier
