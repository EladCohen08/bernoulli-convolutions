import Astra.FactorGoal

/-!
# Combining the sparse-curve, lifting and factor interfaces into `SparseCore`

Two auxiliary polynomials: `P` with `Y`-degree `≤ b`, `X`-degree `≤ ⌊2n/(b+1)⌋`, and `Q` with
`Y`-degree `≤ t₂ = T(m+1)`, `X`-degree `e₂ = ⌊2n/(t₂+1)⌋` (Siegel with `R = 1` for both).
Both vanish at `(x, y)`; `FactorGoal` extracts an irreducible common factor `R` of `Y`-degree
`≤ b` and `X`-degree `≤ e₂`.  Degree one: `linear_contra`.  Otherwise `LiftGoal` gives
`X^n ∣ R(f)` and `SparseCurve` gives `n ≤ C₁ (m+1) e₂ < n`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma combAux_arith_err {Kv δ μ B G J ρ T ℓ n err : ℝ} (hKv : 0 ≤ Kv) (hδv : Kv * δ ≤ μ / 2)
    (hB : B ≤ δ * G) (hJ : J ≤ ρ * (n * G)) (hρ : ρ * (2 * (T + 1) * ℓ) ≤ μ)
    (hG : 0 < G) (hn : 1 ≤ n) (hμ : 0 < μ) (hT : 0 ≤ T) (hℓ : 0 < ℓ)
    (herr : err ≤ Kv * B + T * J * ℓ) : err < μ * (n * G) := by
  have hnG : G ≤ n * G := le_mul_of_one_le_left hG.le hn
  have h1 : Kv * B ≤ μ / 2 * (n * G) := by
    calc Kv * B ≤ Kv * (δ * G) := mul_le_mul_of_nonneg_left hB hKv
      _ = (Kv * δ) * G := by ring
      _ ≤ μ / 2 * G := mul_le_mul_of_nonneg_right hδv hG.le
      _ ≤ μ / 2 * (n * G) := mul_le_mul_of_nonneg_left hnG (by linarith)
  have h2 : T * J * ℓ ≤ (T * ℓ * ρ) * (n * G) := by
    have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ T * ℓ)
    linarith [this]
  have h3 : T * ℓ * ρ < μ / 2 := by
    have e : (T * ℓ * ρ) * (2 * (T + 1)) = T * (ρ * (2 * (T + 1) * ℓ)) := by ring
    have e2 : T * (ρ * (2 * (T + 1) * ℓ)) ≤ T * μ := mul_le_mul_of_nonneg_left hρ hT
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ 2 * (T + 1))
    nlinarith
  have hnG0 : 0 < n * G := by positivity
  have h4 : (T * ℓ * ρ) * (n * G) < μ / 2 * (n * G) := mul_lt_mul_of_pos_right h3 hnG0
  linarith

set_option maxHeartbeats 4000000 in
/-- `SparseCurve`, `LiftGoal` and `FactorGoal` give `SparseCore`. -/
theorem sparseCore_of_goals (a : K) (w : InfinitePlace K) (ha1 : 1 < w a)
    (haM : log (w a) < logM a) (κ : ℝ) (hκ : 0 ≤ κ) (d0 : ℕ) :
    SparseCurve K → LiftGoal K → FactorGoal K → SparseCore a w κ d0 := by
  intro hSC hLG hFG
  obtain ⟨Cs, hCs, hAux⟩ := exists_aux_core (K := K)
  obtain ⟨L, hL_def⟩ : ∃ L, L = logM a := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ, ℓ = log (w a) := ⟨_, rfl⟩
  rw [← hL_def, ← hℓ_def] at haM
  have hℓ : 0 < ℓ := by rw [hℓ_def]; exact log_pos ha1
  have hL : 0 < L := by linarith
  obtain ⟨g0, hg0_def⟩ : ∃ g0 : ℝ, g0 = min (L - ℓ) ℓ := ⟨_, rfl⟩
  have hg0 : 0 < g0 := by rw [hg0_def]; exact lt_min (by linarith) hℓ
  have hg0a : g0 ≤ L - ℓ := by rw [hg0_def]; exact min_le_left _ _
  have hg0b : g0 ≤ ℓ := by rw [hg0_def]; exact min_le_right _ _
  -- the first degree `b`
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ, b = ⌈4 * L / g0⌉₊ + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  obtain ⟨c1, hc1_def⟩ : ∃ c1 : ℝ, c1 = 2 / ((b : ℝ) + 1) := ⟨_, rfl⟩
  have hc1_0 : 0 ≤ c1 := by rw [hc1_def]; positivity
  have hbc1 : ((b : ℝ) + 1) * c1 = 2 := by rw [hc1_def]; field_simp
  have hc1_le : c1 ≤ 1 := by nlinarith
  have hc1L : c1 * L < g0 / 2 := by
    have h1 : 4 * L / g0 < (b : ℝ) + 1 := by
      have := Nat.le_ceil (4 * L / g0)
      rw [hb_def]; push_cast; linarith
    have h2 : 4 * L < ((b : ℝ) + 1) * g0 := by rwa [div_lt_iff₀ hg0] at h1
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (b : ℝ) + 1)
    have e : ((b : ℝ) + 1) * (c1 * L) = 2 * L := by rw [← mul_assoc, hbc1]
    nlinarith
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = L - ℓ - c1 * L := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμ_def]; linarith
  -- the constants from the interfaces at `b`
  obtain ⟨C₁, hC₁, hSCb⟩ := hSC b
  obtain ⟨CL, hCL, hLGb⟩ := hLG b
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = 4 * C₁ + b := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ, F = (Module.finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by rw [hF_def]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨lC, hlC_def⟩ : ∃ lC, lC = log (max 1 Cs) := ⟨_, rfl⟩
  have hlC : 0 ≤ lC := by rw [hlC_def]; exact log_nonneg (le_max_left _ _)
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = μ / (2 * ((T : ℝ) + 1) * ℓ) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  refine ⟨ρ, hρ, fun m => ?_⟩
  -- the second degree `t₂ = T (m+1)`
  obtain ⟨t2, ht2_def⟩ : ∃ t2 : ℕ, t2 = T * (m + 1) := ⟨_, rfl⟩
  have hbt2 : b ≤ t2 := by rw [ht2_def, hT_def]; nlinarith
  have ht2r : (t2 : ℝ) = (4 * C₁ + b) * ((m : ℝ) + 1) := by
    rw [ht2_def, hT_def]; push_cast; ring
  obtain ⟨CF, hCF, hFGt⟩ := hFG t2
  obtain ⟨Es, hEs_def⟩ : ∃ Es : ℝ, Es = (1 + 1) * lC + 1 * ((t2 : ℝ) + 1) * (2 + 2 * κ) :=
    ⟨_, rfl⟩
  have hEs : 0 ≤ Es := by rw [hEs_def]; positivity
  obtain ⟨Kv, hKv_def⟩ : ∃ Kv : ℝ,
      Kv = F * ((t2 + 6) * (t2 + 1 + κ) + Es) + (t2 + 1) * (d0 + 1) * L := ⟨_, rfl⟩
  have hKv : 0 < Kv := by rw [hKv_def]; positivity
  obtain ⟨KF, hKF_def⟩ : ∃ KF : ℝ, KF = CF * (F * Es + 1) := ⟨_, rfl⟩
  have hKF : 0 ≤ KF := by rw [hKF_def]; positivity
  obtain ⟨KH, hKH_def⟩ : ∃ KH : ℝ, KH = KF + F * κ + L := ⟨_, rfl⟩
  have hKH : 0 ≤ KH := by rw [hKH_def]; positivity
  obtain ⟨KLg, hKLg_def⟩ : ∃ KLg : ℝ, KLg = CL * (KH + 1 + κ + d0 * L) := ⟨_, rfl⟩
  have hKLg : 0 ≤ KLg := by rw [hKLg_def]; positivity
  obtain ⟨KLin, hKLin_def⟩ : ∃ KLin : ℝ, KLin = 160 * (KH + F) + F * κ + d0 * L := ⟨_, rfl⟩
  have hKLin : 0 ≤ KLin := by rw [hKLin_def]; positivity
  obtain ⟨KΩ, hKΩ_def⟩ : ∃ KΩ : ℝ, KΩ = KF + KLg + KLin + 1 := ⟨_, rfl⟩
  have hKΩ : 0 < KΩ := by rw [hKΩ_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (μ / (2 * Kv)) (g0 / (4 * KΩ)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; exact lt_min (by positivity) (by positivity)
  have hδv : Kv * δ ≤ μ / 2 := by
    have := min_le_left (μ / (2 * Kv)) (g0 / (4 * KΩ))
    rw [← hδ_def] at this
    calc Kv * δ ≤ Kv * (μ / (2 * Kv)) := mul_le_mul_of_nonneg_left this hKv.le
      _ = μ / 2 := by field_simp
  have hδΩ : KΩ * δ ≤ g0 / 4 := by
    have := min_le_right (μ / (2 * Kv)) (g0 / (4 * KΩ))
    rw [← hδ_def] at this
    calc KΩ * δ ≤ KΩ * (g0 / (4 * KΩ)) := mul_le_mul_of_nonneg_left this hKΩ.le
      _ = g0 / 4 := by field_simp
  obtain ⟨ρ', hρ'_def⟩ : ∃ ρ' : ℝ, ρ' = ρ / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hρ'0 : 0 ≤ ρ' := by rw [hρ'_def]; positivity
  have hρ'e : ρ' * (2 * ((t2 : ℝ) + 1) * ℓ) ≤ μ := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have e : ρ' * (2 * ((t2 : ℝ) + 1) * ℓ) = μ * (((t2 : ℝ) + 1) / (((T : ℝ) + 1) * ((m : ℝ) + 1))) := by
      rw [hρ'_def, hρ_def]; field_simp
    rw [e]
    have : ((t2 : ℝ) + 1) / (((T : ℝ) + 1) * ((m : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (t2 : ℝ) = T * ((m : ℝ) + 1) := by rw [ht2_def]; push_cast; ring
      rw [this]; have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); nlinarith
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro cd I hα hw hd0 hΛ hlg hld hgap hB hJ hcard
  subst hα hw hd0
  have hn := cd.hn
  obtain ⟨n, hn_def⟩ : ∃ n, n = cd.n := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = cd.G := ⟨_, rfl⟩
  rw [← hn_def] at hn hB hJ
  rw [← hG_def] at hB hJ
  rw [← hρ'_def] at hJ
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ((n + cd.D + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hB_def] at hB
  have hB1 : 1 ≤ B := by rw [hB_def]; exact_mod_cast (by omega : 1 ≤ n + cd.D + 1)
  have hB0 : 0 ≤ B := by linarith
  have hG : 0 < (G : ℝ) := by
    by_contra h; push Not at h
    have : δ * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛB : cd.Λ ≤ κ * B := hΛ.trans (mul_le_mul_of_nonneg_left (by
    rw [hB_def]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hκ)
  have hDB : (cd.D : ℝ) ≤ B := by rw [hB_def]; push_cast; linarith
  have hnB : (n : ℝ) + 1 ≤ B := by
    rw [hB_def]; push_cast; linarith [(Nat.cast_nonneg cd.D : (0:ℝ) ≤ _)]
  -- the two degrees
  obtain ⟨c2, hc2_def⟩ : ∃ c2 : ℝ, c2 = 2 / ((t2 : ℝ) + 1) := ⟨_, rfl⟩
  have hc2_0 : 0 ≤ c2 := by rw [hc2_def]; positivity
  have htc2 : ((t2 : ℝ) + 1) * c2 = 2 := by rw [hc2_def]; field_simp
  have hc2c1 : c2 ≤ c1 := by
    rw [hc2_def, hc1_def]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by have : (b : ℝ) ≤ t2 := by exact_mod_cast hbt2
          linarith)
  have hc2_le : c2 ≤ 1 := hc2c1.trans hc1_le
  obtain ⟨e1, he1_def⟩ : ∃ e1, e1 = ⌊c1 * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨e2, he2_def⟩ : ∃ e2, e2 = ⌊c2 * n⌋₊ := ⟨_, rfl⟩
  have he1r : (e1 : ℝ) ≤ c1 * n := by rw [he1_def]; exact Nat.floor_le (by positivity)
  have he2r : (e2 : ℝ) ≤ c2 * n := by rw [he2_def]; exact Nat.floor_le (by positivity)
  have he1r' : c1 * n < e1 + 1 := by rw [he1_def]; exact Nat.lt_floor_add_one _
  have he2r' : c2 * n < e2 + 1 := by rw [he2_def]; exact Nat.lt_floor_add_one _
  have he1n : e1 ≤ n := by
    have : (e1 : ℝ) ≤ n := he1r.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hc1_le)
    exact_mod_cast this
  have he2n : e2 ≤ n := by
    have : (e2 : ℝ) ≤ n := he2r.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hc2_le)
    exact_mod_cast this
  have he2c1 : (e2 : ℝ) ≤ c1 * n :=
    he2r.trans (mul_le_mul_of_nonneg_right hc2c1 (Nat.cast_nonneg _))
  -- `2n < (t+1)(e+1)` for both
  have hq1r : 2 * (n : ℝ) < (((b + 1) * (e1 + 1) : ℕ) : ℝ) := by
    push_cast
    have := mul_lt_mul_of_pos_left he1r' (by positivity : (0:ℝ) < (b : ℝ) + 1)
    have e : ((b : ℝ) + 1) * (c1 * n) = 2 * n := by rw [← mul_assoc, hbc1]
    linarith
  have hq2r : 2 * (n : ℝ) < (((t2 + 1) * (e2 + 1) : ℕ) : ℝ) := by
    push_cast
    have := mul_lt_mul_of_pos_left he2r' (by positivity : (0:ℝ) < (t2 : ℝ) + 1)
    have e : ((t2 : ℝ) + 1) * (c2 * n) = 2 * n := by rw [← mul_assoc, htc2]
    linarith
  have hq1 : n < (b + 1) * (e1 + 1) := by
    have : (n : ℝ) < (((b + 1) * (e1 + 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hq2 : n < (t2 + 1) * (e2 + 1) := by
    have : (n : ℝ) < (((t2 + 1) * (e2 + 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hR1 : (n : ℝ) / (((b + 1) * (e1 + 1) : ℕ) - n) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hR2 : (n : ℝ) / (((t2 + 1) * (e2 + 1) : ℕ) - n) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨P1, hP1, hA1, hH1⟩ := hAux cd I b e1 1 (hn_def ▸ hq1) (hn_def ▸ he1n) zero_le_one
    (by rw [← hn_def]; exact hR1)
  obtain ⟨P2, hP2, hA2, hH2⟩ := hAux cd I t2 e2 1 (hn_def ▸ hq2) (hn_def ▸ he2n) zero_le_one
    (by rw [← hn_def]; exact hR2)
  -- Siegel exponents
  have hE1 : sEP Cs 1 b e1 cd.n I.Hg I.Hd ≤ Es * B := by
    rw [← hn_def, hEs_def, hlC_def, hB_def]
    have := sEP_le (Cs := Cs) zero_le_one hκ hbt2 he1n hn I.hHg I.hHd hlg hld
    push_cast at this ⊢; exact this
  have hE2 : sEP Cs 1 t2 e2 cd.n I.Hg I.Hd ≤ Es * B := by
    rw [← hn_def, hEs_def, hlC_def, hB_def]
    have := sEP_le (Cs := Cs) (t := t2) (T := t2) zero_le_one hκ le_rfl he2n hn I.hHg I.hHd
      hlg hld
    push_cast at this ⊢; exact this
  -- error terms
  have hdD : (cd.d0 : ℝ) + cd.D ≤ ((cd.d0 : ℝ) + 1) * B := by
    have := mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg cd.d0 : (0:ℝ) ≤ cd.d0)
    linarith
  have hJ0 : (0 : ℝ) ≤ cd.J := Nat.cast_nonneg _
  have hErr : ∀ (t : ℕ) (EP : ℝ), t ≤ t2 → 0 ≤ EP → EP ≤ Es * B →
      F * ((t + 6) * (log (((t + 1) * (n + 1) : ℕ) : ℝ) + cd.Λ) + EP) + t * cd.J * ℓ +
        (t + 1) * (cd.d0 + cd.D) * L < μ * (n * G) := by
    intro t EP ht hEP0 hEP
    have htr : (t : ℝ) ≤ t2 := by exact_mod_cast ht
    have hlNb : log (((t + 1) * (n + 1) : ℕ) : ℝ) ≤ ((t2 : ℝ) + 1) * B := by
      refine (log_le_self' (Nat.cast_nonneg _)).trans ?_
      have : (t + 1) * (n + 1) ≤ (t2 + 1) * (n + cd.D + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [hB_def]; exact_mod_cast this
    have h := err_le (F := F) (κ := κ) (L := L) (ℓ := ℓ) (Λ := cd.Λ) (EP := EP) (Es := Es)
      (J := cd.J) (B := B) (d0 := cd.d0) (D := cd.D)
      (lNb := log (((t + 1) * (n + 1) : ℕ) : ℝ)) (t := t) (T := t2) (by linarith) hL.le
      hℓ.le hJ0 (Nat.cast_nonneg _) htr cd.hΛ hΛB hEP
      (log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity))))
      hlNb hdD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← hKv_def] at h
    exact combAux_arith_err hKv.le hδv hB hJ hρ'e hG hn1 hμ (Nat.cast_nonneg _) hℓ h
  -- equation (6) for both
  have hv1 : ev2 P1 cd.x cd.y = 0 := by
    refine cd.vanish_zero hA1 ?_
    rw [← hL_def, ← hℓ_def, ← hF_def, ← hn_def, ← hG_def]
    have h := hErr b _ hbt2 hA1.hEP hE1
    have hm : μ ≤ L - ℓ - c1 * L := by rw [hμ_def]
    have := arith_vanish h he1r hG.le hL.le (Nat.cast_nonneg _) hm
    rw [← hn_def] at this
    push_cast at this ⊢
    linarith
  have hv2 : ev2 P2 cd.x cd.y = 0 := by
    refine cd.vanish_zero hA2 ?_
    rw [← hL_def, ← hℓ_def, ← hF_def, ← hn_def, ← hG_def]
    have h := hErr t2 _ le_rfl hA2.hEP hE2
    have hm : μ ≤ L - ℓ - c1 * L := by rw [hμ_def]
    have := arith_vanish h he2c1 hG.le hL.le (Nat.cast_nonneg _) hm
    rw [← hn_def] at this
    push_cast at this ⊢
    linarith
  -- heights of `P₁`, `P₂`
  obtain ⟨H, hH_def⟩ : ∃ H : ℝ, H = F * (Es * B) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH_def]; positivity
  have hHP1 : ∀ j, HtLe (P1.coeff j) H := fun j => (hH1 j).mono (by
    rw [← hF_def, hH_def]; exact mul_le_mul_of_nonneg_left hE1 (by linarith))
  have hHP2 : ∀ j, HtLe (P2.coeff j) H := fun j => (hH2 j).mono (by
    rw [← hF_def, hH_def]; exact mul_le_mul_of_nonneg_left hE2 (by linarith))
  -- the budgets
  have hcB : ∀ c : ℝ, c ≤ KΩ → c * B ≤ KΩ * B := fun c hc => mul_le_mul_of_nonneg_right hc hB0
  have hFact : CF * (H + n + 1) ≤ KF * B := by
    rw [hKF_def, hH_def]
    have : F * (Es * B) + n + 1 ≤ (F * Es + 1) * B := by linarith
    have := mul_le_mul_of_nonneg_left this hCF.le
    linarith
  have hgoal : ∀ Ω target : ℝ, Ω ≤ KΩ * B → g0 / 2 * G ≤ target → Ω < target :=
    fun Ω target hΩ ht => arith_omega hKΩ.le hδΩ hB hΩ ht hG hg0
  -- the common factor
  obtain ⟨R, hRirr, hR1d, hRP, hRe, hRH, hRv⟩ := hFGt P1 P2 n e2 H cd.x cd.y hP1 hP2
    (hA1.hP.trans hbt2) hA2.hP (fun j => (hA1.he j).trans he1n) hA2.he he2n hHP1 hHP2 hv1 hv2
    (by
      rw [cd.logHeight_x, ← hG_def, ← hL_def]
      refine hgoal _ _ (hFact.trans (hcB _ (by rw [hKΩ_def]; linarith))) ?_
      have : g0 / 2 ≤ L := by linarith
      calc g0 / 2 * G ≤ L * G := mul_le_mul_of_nonneg_right this hG.le
        _ = G * L := by ring)
  have hR0 : R ≠ 0 := hRirr.ne_zero
  have hRb : R.natDegree ≤ b := hRP.trans hA1.hP
  obtain ⟨H', hH'_def⟩ : ∃ H' : ℝ, H' = CF * (H + n + 1) + (F * cd.Λ + cd.D * L) :=
    ⟨_, rfl⟩
  have hCFH : 0 ≤ CF * (H + n + 1) := by positivity
  have hFΛ : 0 ≤ F * cd.Λ := mul_nonneg (by linarith) cd.hΛ
  have hDL : 0 ≤ (cd.D : ℝ) * L := by positivity
  have hRH' : ∀ j, HtLe (R.coeff j) H' := fun j => (hRH j).mono (by rw [hH'_def]; linarith)
  have hHf : HtLe cd.f H' := cd.htLe_f.mono (by
    rw [← hF_def, ← hL_def, hH'_def]; linarith)
  have hH'B : H' ≤ KH * B := by
    rw [hH'_def, hKH_def]
    have h1 := mul_le_mul_of_nonneg_left hΛB (by linarith : (0:ℝ) ≤ F)
    have h2 := mul_le_mul_of_nonneg_right hDB hL.le
    have e : (KF + F * κ + L) * B = KF * B + F * (κ * B) + B * L := by ring
    rw [e]
    linarith
  rcases (by omega : R.natDegree = 1 ∨ 2 ≤ R.natDegree) with h1 | h2
  · -- a linear factor
    have hBase : 20 * (((1 : ℕ) : ℝ) + 1) ^ 3 * (H' + Module.finrank ℚ K * n) +
        Module.finrank ℚ K * cd.Λ + cd.d0 * logM cd.α ≤ KΩ * B := by
      rw [← hF_def, ← hL_def]
      refine le_trans ?_ (hcB KLin (by rw [hKΩ_def]; linarith))
      rw [hKLin_def]
      have := mul_le_mul_of_nonneg_left hΛB (by linarith : (0:ℝ) ≤ F)
      have h3 : F * n ≤ F * B := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : (cd.d0 : ℝ) * L * 1 ≤ cd.d0 * L * B :=
        mul_le_mul_of_nonneg_left hB1 (by positivity)
      have e20 : (20 : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ 3 = 160 := by norm_num
      rw [e20]
      linarith
    refine cd.linear_contra (t2 := 1) (e2 := e2) (N := n) (Λs := H') hR0 h1.le hRv hR0 h1.le
      hRv (fun j => (hRe j).trans he2n) hRe he2n (by have := cd.hfdeg; omega) hn hRH' hRH'
      hHf hgap ?_ ?_
    · refine hgoal _ _ hBase ?_
      rw [← hL_def, ← hℓ_def, ← hG_def]
      have : g0 / 2 ≤ L - ℓ := by linarith
      calc g0 / 2 * G ≤ (L - ℓ) * G := mul_le_mul_of_nonneg_right this hG.le
        _ = G * (L - ℓ) := by ring
    · refine hgoal _ _ hBase ?_
      rw [← hL_def, ← hℓ_def, ← hG_def, ← hn_def]
      have h5 : (e2 : ℝ) * L ≤ n * (g0 / 2) := by
        have := mul_le_mul_of_nonneg_right he2c1 hL.le
        have e : c1 * n * L = n * (c1 * L) := by ring
        rw [e] at this
        have := mul_le_mul_of_nonneg_left hc1L.le (by linarith : (0:ℝ) ≤ n)
        linarith
      have h6 := mul_le_mul_of_nonneg_right hn1 (by linarith : (0:ℝ) ≤ g0 / 2)
      have h7 : (n : ℝ) * g0 ≤ n * ℓ := mul_le_mul_of_nonneg_left hg0b (by linarith)
      have : g0 / 2 ≤ n * ℓ - e2 * L := by linarith
      calc g0 / 2 * G ≤ (n * ℓ - e2 * L) * G := mul_le_mul_of_nonneg_right this hG.le
        _ = G * (n * ℓ - e2 * L) := by ring
  · -- a factor of degree at least two
    have hdiv : X ^ cd.n ∣ R.eval cd.f := by
      refine hLGb cd R H' hRb (fun j => (hRe j).trans (hn_def ▸ he2n)) hRH' hHf hRv ?_
      rw [← hL_def, ← hℓ_def, ← hn_def, ← hG_def]
      refine hgoal _ _ ?_ ?_
      · refine le_trans ?_ (hcB KLg (by rw [hKΩ_def]; linarith))
        rw [hKLg_def]
        have h4 : (cd.d0 : ℝ) * L * 1 ≤ cd.d0 * L * B :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
        have : H' + n + 1 + cd.Λ + cd.d0 * L ≤ (KH + 1 + κ + cd.d0 * L) * B := by linarith
        have := mul_le_mul_of_nonneg_left this hCL.le
        linarith
      · have : g0 / 2 ≤ L - ℓ := by linarith
        calc g0 / 2 * G ≤ (L - ℓ) * G := mul_le_mul_of_nonneg_right this hG.le
          _ = G * (L - ℓ) := by ring
    have hsp := hSCb R cd.f cd.n e2 hRirr h2 hRb hRe hdiv
    have hsp' : (n : ℝ) ≤ C₁ * ((m : ℝ) + 1) * e2 := by
      have h1 : cd.f.support.card + 1 ≤ m + 1 := by omega
      have : cd.n ≤ C₁ * (m + 1) * e2 :=
        hsp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
      rw [hn_def]; exact_mod_cast this
    have hC₁r : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h3 : (e2 : ℝ) * ((t2 : ℝ) + 1) ≤ 2 * n := by
      have := mul_le_mul_of_nonneg_right he2r (by positivity : (0:ℝ) ≤ (t2 : ℝ) + 1)
      have e : c2 * n * ((t2 : ℝ) + 1) = 2 * n := by rw [← htc2]; ring
      linarith
    have h4 : (n : ℝ) * ((t2 : ℝ) + 1) ≤ C₁ * ((m : ℝ) + 1) * (2 * n) := by
      have := mul_le_mul_of_nonneg_right hsp' (by positivity : (0:ℝ) ≤ (t2 : ℝ) + 1)
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ C₁ * ((m : ℝ) + 1))
      linarith
    rw [ht2r] at h4
    have h6 : 0 ≤ (C₁ : ℝ) * ((m : ℝ) + 1) * n := by positivity
    have h7 : 0 ≤ (b : ℝ) * ((m : ℝ) + 1) * n := by positivity
    linarith

end Astra.Fourier
