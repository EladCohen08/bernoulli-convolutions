import Renyi.SqCode
import Astra.Sahlsten

/-! # The arithmetic input to sparse addition -/
open Polynomial Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def deviations (β d ξ : ℝ) (s r : ℕ) :=
  (Ico s (s+r)).filter fun t => d ≤ gap (ξ * β^t)

def WindowInput (β d : ℝ) :=
  ∃ (ρ : ℝ) (e : ℕ), 0 < ρ ∧
    ∀ m : ℕ, ∃ L0 : ℕ, ∀ L ≥ L0, ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ β →
      m < (deviations β d ξ ⌊min (ρ/(m+1)) 1 * L / 4⌋₊ (L+e)).card

lemma window_input {β : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase β F) :
    WindowInput β (1/Fourier.coeffSum F) := by
  have := h.nf
  have hlog : log β < Fourier.logM h.setup.a := by
    show log β < Height.logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ β)
    rw [NumberField.logHeight₁_eq,h.inf_height]
    linarith only [h.log_lead_le, log_lt_log h.α_pos h.lt_mahler]
  have hcore : Fourier.SparseCore h.setup.a h.setup.w0 h.setup.κ h.setup.d :=
    Fourier.sparseCore_of_goals _ _ (by rw [h.setup.w0_a]; exact h.one_lt)
      (by rw [h.setup.w0_a]; exact hlog) _ h.setup.κ_nonneg _ Sparse.sparse_curve
      Fourier.liftGoal Fourier.common_factor
  obtain ⟨ρ,hρ,H⟩ := h.setup.window_count_sparse hcore
  refine ⟨ρ,h.setup.d,hρ,fun m => ?_⟩
  obtain ⟨L0,hl⟩ := H m
  refine ⟨L0,fun L he ξ h1 h2 => ?_⟩
  unfold deviations
  rw [← add_assoc]
  exact hl L he ξ h1 h2

end
end Astra.Square
#print axioms Astra.Square.window_input
