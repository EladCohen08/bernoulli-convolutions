import Astra.CountDevA

noncomputable section
open Polynomial NumberField Real
set_option linter.unusedSectionVars false
namespace Astra.Fourier
variable {K : Type*} [Field K] [NumberField K]
namespace RealSetup
variable (S : RealSetup K)

/-- No admissible window with at most `m` occupied cells, from `SparseCore`. -/
theorem window_false_sparse {ρ : ℝ}
    (hcore : ∀ m : ℕ, ∃ δ > (0:ℝ), ∀ (cd : CoreData K) (I : IntData cd),
      cd.α = S.a → cd.w0 = S.w0 → cd.d0 = S.d →
      cd.Λ ≤ S.κ * (cd.D + 1) → log I.Hg ≤ S.κ * (cd.D + 1) →
      log I.Hd ≤ S.κ * (cd.D + 1) → 1 ≤ cd.w0 (cd.f.eval cd.x - cd.y) →
      ((cd.n + cd.D + 1 : ℕ) : ℝ) ≤ δ * cd.G →
      (cd.J : ℝ) ≤ ρ / (m+1) * (cd.n * cd.G) →
      cd.f.support.card ≤ m → False) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ J0 : ℕ, ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ S.α →
      ∀ n G J D : ℕ, 1 ≤ n → D ≤ G → J0 ≤ J →
      ((n + D + 1 : ℕ) : ℝ) ≤ δ * G → (J : ℝ) ≤ ρ / (m + 1) * (n * G) →
      (∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
        distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) →
      (cellf S.a S.F (rnd ξ S.α) J G D n).support.card ≤ m → False := by
  obtain ⟨δ, hδ, H⟩ := hcore m
  obtain ⟨J0, hJ0⟩ := S.exists_J0
  refine ⟨δ, hδ, J0, fun ξ hξ1 hξ n G J D hn hDG hJ hδ' hρ' hdev hsupp => ?_⟩
  have hξ0 : 0 ≤ ξ := by linarith
  exact H (S.mkCore ξ hξ0 hξ n G J D hn hDG hdev) (S.mkInt ξ hξ0 hξ n G J D hn hDG hdev)
    rfl rfl rfl (S.ΛW_le D) (S.log_HgW_le D) (S.log_HdW_le D)
    (S.gap_W hξ1 hDG hdev (hJ0 J hJ)) hδ' hρ' hsupp

/-- With `m` fixed, every long window `[s, s + L + d)`, `s = ⌊ρ₁ L / 4⌋`,
`ρ₁ = min (ρ / (m + 1)) 1`, has more than `m` deviations. -/
theorem window_count_sparse (hsc : SparseCore S.a S.w0 S.κ S.d) :
    ∃ ρ > (0 : ℝ), ∀ m : ℕ, ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ S.α →
      m < (S.winDev ξ ⌊min (ρ / (m + 1)) 1 * L / 4⌋₊ L).card := by
  obtain ⟨ρ, hρ, hcore⟩ := hsc
  refine ⟨ρ, hρ, fun m => ?_⟩
  obtain ⟨δ, hδ, J0, H⟩ := S.window_false_sparse hcore m
  set δ1 := min δ 1 with hδ1
  set ρ1 := min (ρ / (m + 1)) 1 with hρ1
  have hδ10 : 0 < δ1 := lt_min hδ one_pos
  have hρ10 : 0 < ρ1 := lt_min (by positivity) one_pos
  set M : ℕ := ⌈4 / ρ1⌉₊ + S.d with hMdef
  have hdM : S.d ≤ M := by omega
  have hM : 4 ≤ (M : ℝ) * ρ1 := by
    have := Nat.le_ceil (4 / ρ1)
    rw [div_le_iff₀ hρ10] at this
    have h2 : ((⌈4 / ρ1⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (show ⌈4 / ρ1⌉₊ ≤ M by omega)
    nlinarith
  set A : ℕ := ⌈8 * M / δ1⌉₊ + 2 with hAdef
  have hA : 8 * (M : ℝ) ≤ δ1 * A := by
    have := Nat.le_ceil (8 * (M : ℝ) / δ1)
    rw [div_le_iff₀ hδ10] at this
    have h2 : (⌈8 * (M : ℝ) / δ1⌉₊ : ℝ) ≤ A := by rw [hAdef]; push_cast; linarith
    nlinarith
  have hA2 : (2 : ℝ) ≤ A := by
    rw [hAdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈8 * (M : ℝ) / δ1⌉₊]
  set C : ℝ := (M : ℝ) ^ 2 * (2 * (10 + S.d)) with hC
  have hC0 : 0 ≤ C := by positivity
  set P : ℝ := (A : ℝ) ^ (2 * m) * C with hP
  refine ⟨⌈4 * (J0 + 1) / ρ1⌉₊ + S.d + ⌈P / δ1⌉₊ + 1, fun L hL ξ hξ1 hξ => ?_⟩
  have hLr : (⌈4 * (J0 + 1) / ρ1⌉₊ : ℝ) + S.d + ⌈P / δ1⌉₊ + 1 ≤ L := by exact_mod_cast hL
  have hc1 := Nat.le_ceil (4 * ((J0 : ℝ) + 1) / ρ1)
  have hc2 := Nat.le_ceil (P / δ1)
  have hd0 : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
  have hc10 : (0 : ℝ) ≤ ⌈4 * ((J0 : ℝ) + 1) / ρ1⌉₊ := Nat.cast_nonneg _
  have hc20 : (0 : ℝ) ≤ ⌈P / δ1⌉₊ := Nat.cast_nonneg _
  have hLJ : (J0 : ℝ) + 1 ≤ ρ1 * L / 4 := by
    have : 4 * ((J0 : ℝ) + 1) / ρ1 ≤ L := by linarith
    rw [div_le_iff₀ hρ10] at this; linarith
  have hdL : S.d ≤ L := by
    have : (S.d : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hPL : P ≤ δ1 * L := by
    have : P / δ1 ≤ L := by linarith
    rw [div_le_iff₀ hδ10] at this; linarith
  by_contra hlt
  push Not at hlt
  have hsmall : (A : ℝ) ^ (2 * (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card) * C ≤ δ1 * L := by
    refine le_trans ?_ hPL
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hC0
  exact S.no_small_window_sparse H hδ10 (min_le_left _ _) (min_le_right _ _) hρ10
    (min_le_left _ _) (min_le_right _ _) hdM hM hA
    (by exact_mod_cast (show (1 : ℝ) ≤ A by linarith)) hLJ hdL hξ1 hξ hsmall hlt

end RealSetup
end Astra.Fourier
