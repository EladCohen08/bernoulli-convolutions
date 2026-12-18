import Astra.Fourier.Section3

/-!
# Section 3: every window `[s, s + L + d)`, `s = ⌊ρ₁ L / 4⌋`, has `≫ log L` deviations

`no_small_window`: if the window has `m` deviations with `A^{2m} M² 2(10+d) ≤ δ₁ L`, the
Dirichlet multiplier `k ≤ A^m` produces cells `(n, G, J, D)` satisfying all hypotheses of
`window_false` — contradiction.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

namespace RealSetup

variable (S : RealSetup K)

/-- Deviations of `ξ α^t` in the window `[s, s + L + d)`. -/
def winDev (ξ : ℝ) (s L : ℕ) : Finset ℕ :=
  (Finset.Ico s (s + L + S.d)).filter (fun t => 1 / S.Hs ≤ distZ (ξ * S.α ^ t))

/-- Real-arithmetic core of the cell-size bookkeeping. -/
lemma cell_arith {δ1 ρ1 M A k' G L E s d : ℝ} (hδ1 : 0 < δ1) (hδ11 : δ1 ≤ 1) (hρ1 : 0 < ρ1)
    (hρ11 : ρ1 ≤ 1) (hMρ : 4 ≤ M * ρ1) (hMA : 8 * M ≤ δ1 * A) (hA : 0 < A) (hk'M : M ≤ k')
    (hk'1 : 1 ≤ k') (hd : 0 ≤ d) (hG0 : 0 ≤ G) (hF1 : k' ^ 2 * (2 * (10 + d)) ≤ δ1 * L)
    (hLk : L < k' * (G + 1)) (hkG : k' * G ≤ L) (hE : E ≤ M * (G + 1) / A + 2 * k' + 1)
    (hs : s ≤ ρ1 * L / 4) :
    k' + 2 * E + d + 1 ≤ δ1 * G ∧ s + G ≤ ρ1 * ((k' - 1) * G) := by
  have hM0 : 0 < M := by nlinarith
  have hMA' : M * (G + 1) / A ≤ δ1 * (G + 1) / 8 := by
    rw [div_le_iff₀ hA]
    have : M * (G + 1) * 8 ≤ δ1 * A * (G + 1) := by nlinarith
    nlinarith
  have hδG : 2 * (10 + d) * k' < δ1 * (G + 1) := by
    have h1 : k' * (2 * (10 + d) * k') < k' * (δ1 * (G + 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left h1 (by linarith)
  have hdk : d ≤ d * k' := by nlinarith
  constructor
  · nlinarith
  · have hMG : M * G ≤ L := (mul_le_mul_of_nonneg_right hk'M hG0).trans hkG
    have hGL : 4 * G ≤ ρ1 * L := by
      nlinarith [mul_le_mul_of_nonneg_right hMρ hG0, mul_le_mul_of_nonneg_left hMG hρ1.le]
    have hk20 : 20 * k' ≤ L := by nlinarith
    have hnG : L - k' - G ≤ (k' - 1) * G := by nlinarith
    nlinarith

lemma no_small_window {δ ρ δ1 ρ1 : ℝ} {J0 : ℕ}
    (H : ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ S.α → ∀ n G J D : ℕ, 1 ≤ n → D ≤ G → J0 ≤ J →
      ((n + D + 1 : ℕ) : ℝ) ≤ δ * G → (J : ℝ) ≤ ρ * (n * G) →
      (∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
        distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) → False)
    (hδ1 : 0 < δ1) (hδ1δ : δ1 ≤ δ) (hδ11 : δ1 ≤ 1) (hρ1 : 0 < ρ1) (hρ1ρ : ρ1 ≤ ρ)
    (hρ11 : ρ1 ≤ 1) {M A : ℕ} (hM : 4 ≤ M * ρ1) (hA : 8 * M ≤ δ1 * A) (hA1 : 1 ≤ A)
    {L : ℕ} (hLJ : (J0 : ℝ) + 1 ≤ ρ1 * L / 4) (hdL : S.d ≤ L)
    {ξ : ℝ} (hξ1 : 1 ≤ ξ) (hξ : ξ ≤ S.α)
    (hsmall : (A : ℝ) ^ (2 * (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card) *
      (M ^ 2 * (2 * (10 + S.d))) ≤ δ1 * L) : False := by
  set s := ⌊ρ1 * L / 4⌋₊ with hs
  set T := S.winDev ξ s L with hT
  set m := T.card with hm
  have hLpos : (0 : ℝ) < L := by
    have : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
    nlinarith
  have hL0 : 0 < L := by exact_mod_cast hLpos
  have hM4 : (4 : ℝ) ≤ M := by nlinarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  obtain ⟨k, hk1, hkA, hq⟩ := dirichlet_int T (fun t => t - s) hL0 hA1
  set k' := M * k with hk'
  set G := L / k' with hG
  set E := M * (G + 1) / A + 2 * k' + 1 with hE
  set w := E + S.d with hw
  set D := 2 * E + S.d + 1 with hD
  set n := k' - 1 with hn
  set J := s + G - w with hJ
  have hk'1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hk'M : M ≤ k' := Nat.le_mul_of_pos_right M hk1
  -- real facts
  have hkr : (k : ℝ) ≤ (A : ℝ) ^ m := by exact_mod_cast hkA
  have hk'r : (k' : ℝ) = M * k := by rw [hk']; push_cast; ring
  have hF1 : (k' : ℝ) ^ 2 * (2 * (10 + S.d)) ≤ δ1 * L := by
    have h1 : (k' : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (A : ℝ) ^ (2 * m) := by
      rw [hk'r, mul_pow, pow_mul]
      have : (k : ℝ) ^ 2 ≤ ((A : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkr 2
      have : ((A : ℝ) ^ m) ^ 2 = ((A : ℝ) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      nlinarith [sq_nonneg (M : ℝ)]
    have h2 : (0 : ℝ) ≤ 2 * (10 + S.d) := by positivity
    calc (k' : ℝ) ^ 2 * (2 * (10 + S.d)) ≤ (M : ℝ) ^ 2 * (A : ℝ) ^ (2 * m) * (2 * (10 + S.d)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = (A : ℝ) ^ (2 * m) * (M ^ 2 * (2 * (10 + S.d))) := by ring
      _ ≤ δ1 * L := hsmall
  have hk'0 : 0 < k' := by omega
  have hLkN : L < k' * (G + 1) := by
    have h1 := Nat.div_add_mod L k'
    have h2 := Nat.mod_lt L hk'0
    rw [← hG] at h1
    nlinarith
  have hkGN : k' * G ≤ L := Nat.mul_div_le L k'
  have hLk : (L : ℝ) < k' * (G + 1) := by exact_mod_cast hLkN
  have hkG : (k' : ℝ) * G ≤ L := by exact_mod_cast hkGN
  have hEr : (E : ℝ) ≤ M * (G + 1) / A + 2 * k' + 1 := by
    rw [hE]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := M * (G + 1)) (n := A)
    push_cast at this
    linarith
  have hsr : (s : ℝ) ≤ ρ1 * L / 4 := Nat.floor_le (by positivity)
  obtain ⟨hc1, hc2⟩ := cell_arith (s := (s : ℝ)) (d := (S.d : ℝ)) hδ1 hδ11 hρ1 hρ11 hM hA
    (by exact_mod_cast hA1) (by exact_mod_cast hk'M) (by exact_mod_cast hk'1) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hF1 hLk hkG hEr hsr
  -- consequences in ℕ
  have hnD : ((n + D + 1 : ℕ) : ℝ) = k' + 2 * E + S.d + 1 := by
    rw [hn, hD]; push_cast [hk'1]; ring
  have hδG : ((n + D + 1 : ℕ) : ℝ) ≤ δ * G := by
    rw [hnD]; refine hc1.trans (mul_le_mul_of_nonneg_right hδ1δ (Nat.cast_nonneg _))
  have hDG : D ≤ G := by
    have : (D : ℝ) ≤ G := by
      have h1 : (D : ℝ) ≤ ((n + D + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h2 : δ1 * (G : ℝ) ≤ G := by
        have : (0 : ℝ) ≤ G := Nat.cast_nonneg _
        nlinarith
      rw [hnD] at h1; linarith
    exact_mod_cast this
  have hwG : w ≤ G := by omega
  have hJw : J + w = s + G := by omega
  have hsJ0 : J0 ≤ s := by
    rw [hs]; exact Nat.le_floor (by linarith)
  have hJ0 : J0 ≤ J := by omega
  have hnN : n * G + G = k' * G := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hn, Nat.sub_add_cancel hk'1]
  have hreg : J + n * G ≤ s + L := by omega
  have hJr : (J : ℝ) ≤ ρ * (n * G) := by
    have h1 : (J : ℝ) ≤ s + G := by
      have : J ≤ s + G := by omega
      exact_mod_cast this
    have h2 : ((n : ℕ) : ℝ) = k' - 1 := by rw [hn]; push_cast [hk'1]; ring
    rw [h2]
    have h3 : (0 : ℝ) ≤ (k' - 1) * G := by
      have : (1 : ℝ) ≤ k' := by exact_mod_cast hk'1
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h1.trans (hc2.trans (mul_le_mul_of_nonneg_right hρ1ρ h3))
  have hM4N : 4 ≤ M := by exact_mod_cast hM4
  have hn1 : 1 ≤ n := by omega
  -- the cells avoid deviations
  have hcell : ∀ t, s ≤ t → t < s + L + S.d → (1 / S.Hs ≤ distZ (ξ * S.α ^ t)) →
      ∃ Q r : ℤ, ((t - s : ℕ) : ℤ) - G + (E + S.d) = Q * G + r ∧ (S.d : ℤ) < r ∧
        r < 2 * E + S.d := by
    intro t h1 h2 h3
    have htT : t ∈ T := by
      rw [hT, winDev, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨q, hq'⟩ := hq t htT
    have hq'' : (A : ℤ) * |(k : ℤ) * ((t - s : ℕ) : ℤ) - q * L| < L := hq'
    have hp : t - s < L + S.d := by omega
    have hA0 : 0 < A := by omega
    have hM0 : 0 < M := by omega
    exact cell_of_approx (p := t - s) hL0 hA0 hM0 hk1 hdL hp hq'' hG hE
  have hdev := hdev_of_cells (P := fun t => 1 / S.Hs ≤ distZ (ξ * S.α ^ t)) hJw hw hD hreg
    hcell
  exact H ξ hξ1 hξ n G J D hn1 hDG hJ0 hδG hJr
    (fun i hi s' h1 h2 k hk => not_le.mp (hdev i hi s' h1 h2 k hk))

/-- **Section 3**: every window has `≥ c log L` deviations. -/
theorem window_count (hM2 : 2 * log S.α < logM S.a) :
    ∃ c > (0 : ℝ), ∃ ρ1 > (0 : ℝ), ρ1 ≤ 1 ∧ ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ ξ : ℝ, 1 ≤ ξ →
      ξ ≤ S.α → c * log L ≤ (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card := by
  obtain ⟨δ, hδ, ρ, hρ, J0, H⟩ := S.window_false hM2
  set δ1 := min δ 1 with hδ1
  set ρ1 := min ρ 1 with hρ1
  have hδ10 : 0 < δ1 := lt_min hδ one_pos
  have hρ10 : 0 < ρ1 := lt_min hρ one_pos
  set M : ℕ := ⌈4 / ρ1⌉₊ with hMdef
  have hM : 4 ≤ (M : ℝ) * ρ1 := by
    have := Nat.le_ceil (4 / ρ1)
    rw [div_le_iff₀ hρ10] at this; exact this
  set A : ℕ := ⌈8 * M / δ1⌉₊ + 2 with hAdef
  have hA : 8 * (M : ℝ) ≤ δ1 * A := by
    have := Nat.le_ceil (8 * (M : ℝ) / δ1)
    rw [div_le_iff₀ hδ10] at this
    have h2 : (⌈8 * (M : ℝ) / δ1⌉₊ : ℝ) ≤ A := by rw [hAdef]; push_cast; linarith
    nlinarith
  have hA2 : (2 : ℝ) ≤ A := by rw [hAdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈8 * (M : ℝ) / δ1⌉₊]
  have hlogA : 0 < log (A : ℝ) := log_pos (by linarith)
  set C : ℝ := (M : ℝ) ^ 2 * (2 * (10 + S.d)) with hC
  have hM0 : (0 : ℝ) < M := by nlinarith [min_le_right ρ 1]
  have hC0 : 0 < C := by positivity
  refine ⟨1 / (4 * log A), by positivity, ρ1, hρ10, min_le_right _ _,
    ⌈4 * (J0 + 1) / ρ1⌉₊ + S.d + ⌈(C / δ1) ^ 2⌉₊ + 1, fun L hL ξ hξ1 hξ => ?_⟩
  have hLr : (⌈4 * (J0 + 1) / ρ1⌉₊ : ℝ) + S.d + ⌈(C / δ1) ^ 2⌉₊ + 1 ≤ L := by exact_mod_cast hL
  have hc1 := Nat.le_ceil (4 * ((J0 : ℝ) + 1) / ρ1)
  have hc2 := Nat.le_ceil ((C / δ1) ^ 2)
  have hd0 : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
  have hLJ : (J0 : ℝ) + 1 ≤ ρ1 * L / 4 := by
    have : 4 * ((J0 : ℝ) + 1) / ρ1 ≤ L := by
      have : (0 : ℝ) ≤ ⌈(C / δ1) ^ 2⌉₊ := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hρ10] at this; linarith
  have hdL : S.d ≤ L := by
    have : (S.d : ℝ) ≤ L := by
      have : (0 : ℝ) ≤ ⌈4 * ((J0 : ℝ) + 1) / ρ1⌉₊ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ⌈(C / δ1) ^ 2⌉₊ := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hCL : (C / δ1) ^ 2 ≤ L := by
    have : (0 : ℝ) ≤ ⌈4 * ((J0 : ℝ) + 1) / ρ1⌉₊ := Nat.cast_nonneg _
    linarith
  have hL1 : (1 : ℝ) ≤ L := by
    have : (0 : ℝ) ≤ ⌈4 * ((J0 : ℝ) + 1) / ρ1⌉₊ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ⌈(C / δ1) ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  by_contra hlt
  push Not at hlt
  set m := (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card
  -- `A^{2m} C < δ₁ L`
  have hlogL : 0 ≤ log (L : ℝ) := log_nonneg hL1
  have hm : 2 * (m : ℝ) * log A < log L / 2 := by
    have := hlt
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hCδ : log (C / δ1) ≤ log L / 2 := by
    have h1 : log ((C / δ1) ^ 2) ≤ log L := log_le_log (by positivity) hCL
    rw [log_pow] at h1; push_cast at h1; linarith
  have hsmall : (A : ℝ) ^ (2 * m) * C < δ1 * L := by
    have hpos : 0 < (A : ℝ) ^ (2 * m) * C := by positivity
    rw [← log_lt_log_iff hpos (by positivity), log_mul (by positivity) hC0.ne',
      log_mul hδ10.ne' (by positivity), log_pow]
    rw [log_div hC0.ne' hδ10.ne'] at hCδ
    push_cast
    linarith
  exact S.no_small_window H hδ10 (min_le_left _ _) (min_le_right _ _) hρ10 (min_le_left _ _)
    (min_le_right _ _) hM hA (by exact_mod_cast (show (1 : ℝ) ≤ A by linarith)) hLJ hdL hξ1 hξ
    hsmall.le

end RealSetup

end Astra.Fourier
