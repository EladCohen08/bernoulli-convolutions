import Astra.Fourier.RecurBuild

/-!
# No admissible window (case `M > α²`)

Combining `mkCore`/`mkInt` (Section 2) with `core_M2` (Sections 4–6, `K₁ = 1`):
there are `δ, ρ > 0` and `J₀` such that for every `ξ ∈ [1, α]` no cell pattern
`(n, G, J, D)` with `n + D + 1 ≤ δ G`, `J₀ ≤ J ≤ ρ n G` is free of deviations outside the
cell heads.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

namespace RealSetup

variable (S : RealSetup K)

lemma exists_J0 : ∃ J0 : ℕ, ∀ J, J0 ≤ J → 1 + S.Hs * S.d * S.Bx ^ S.d ≤ S.α ^ J * S.Fd := by
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt ((1 + S.Hs * S.d * S.Bx ^ S.d) / S.Fd) S.hα1
  refine ⟨J0, fun J hJ => ?_⟩
  have h1 := (div_lt_iff₀ S.Fd_pos).mp hJ0
  have h2 : S.α ^ J0 ≤ S.α ^ J := pow_le_pow_right₀ S.hα1.le hJ
  nlinarith [S.Fd_pos]

/-- **No admissible window** when `M > α²`. -/
theorem window_false (hM2 : 2 * log S.α < logM S.a) :
    ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ J0 : ℕ, ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ S.α →
      ∀ n G J D : ℕ, 1 ≤ n → D ≤ G → J0 ≤ J →
      ((n + D + 1 : ℕ) : ℝ) ≤ δ * G → (J : ℝ) ≤ ρ * (n * G) →
      (∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
        distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) → False := by
  obtain ⟨δ, hδ, ρ, hρ, H⟩ := core_M2 S.a S.w0 (by rw [S.w0_a]; exact S.hα1)
    (by rw [S.w0_a]; exact hM2) S.κ S.κ_nonneg S.d
  obtain ⟨J0, hJ0⟩ := S.exists_J0
  refine ⟨δ, hδ, ρ, hρ, J0, fun ξ hξ1 hξ n G J D hn hDG hJ hδ' hρ' hdev => ?_⟩
  have hξ0 : 0 ≤ ξ := by linarith
  exact H (S.mkCore ξ hξ0 hξ n G J D hn hDG hdev) (S.mkInt ξ hξ0 hξ n G J D hn hDG hdev)
    rfl rfl rfl (S.ΛW_le D) (S.log_HgW_le D) (S.log_HdW_le D)
    (S.gap_W hξ1 hDG hdev (hJ0 J hJ)) hδ' hρ'

end RealSetup

end Astra.Fourier
