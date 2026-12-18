import Astra.SparseCurve
import Astra.CombineAuxA
import Astra.CommonFactor
import Astra.Lifting
import Astra.CountDev
import Astra.ManyToFast
import Astra.RootTests

/-! # Bernoulli convolutions with a non-Salem algebraic reciprocal

For a > 1 algebraic and non-Salem, the law of ∑ ±a⁻ʲ has faster than
polylogarithmic Fourier decay precisely when a is not Pisot or a = 2.

The argument below uses the sparse curve estimate at each fixed
degree. It does not require either quantitative rate from equation (2)
of the algebraic powers manuscript.
-/
open Polynomial Real MeasureTheory Filter
open scoped Topology
namespace Astra

theorem Fourier.AlgBase.many {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F) :
    Fourier.ManyDeviations a F := by
  have := h.nf
  have hlog : log a < Fourier.logM h.setup.a := by
    show log a < Height.logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ a)
    rw [NumberField.logHeight₁_eq,h.inf_height]
    linarith only [h.log_lead_le, log_lt_log h.α_pos h.lt_mahler]
  apply Fourier.manyDeviations_of_sparseCore h.setup
  exact Fourier.sparseCore_of_goals _ _ (by rw [h.setup.w0_a]; exact h.one_lt)
    (by rw [h.setup.w0_a]; exact hlog) _ h.setup.κ_nonneg _ Sparse.sparse_curve
    Fourier.liftGoal Fourier.common_factor

theorem non_salem_classification : NonSalemClassification := by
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
      exact Fourier.fast_of_many hg hg.many
    · exact dyadic_fast

/-- Sahlsten, Problem 2.7. The frequency convention is exp(iπtx).
The filter takes both tails, |t| → ∞. -/
theorem sahlsten {a : ℝ} (ha : 1 < a) (halg : IsAlgebraic ℚ a) (hs : ¬ IsSalem a) :
    (∀ A : ℝ, 0 < A → Tendsto
      (fun t : ℝ => (log |t|)^A * ‖charFun (signLaw a) (t*π)‖)
      (comap abs atTop) (𝓝 0)) ↔ ¬ IsPisot a ∨ a = 2 :=
  (limit_iff_fast a).trans (classify non_salem_classification ha halg hs)

end Astra
#print axioms Astra.Fourier.AlgBase.many
#print axioms Astra.non_salem_classification
#print axioms Astra.sahlsten
