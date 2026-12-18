import Astra.Fourier.CoreM2

/-!
# `core_M2`: no `CoreData` with small `B/G` and `J/(nG)` when `M > α²`
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma err_le {F κ L ℓ Λ EP Es J B d0 D lNb t T : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hℓ : 0 ≤ ℓ) (hJ : 0 ≤ J) (ht0 : 0 ≤ t) (htT : t ≤ T) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ κ * B) (hEP : EP ≤ Es * B) (hNb0 : 0 ≤ lNb) (hNb : lNb ≤ (T + 1) * B)
    (hd : d0 + D ≤ (d0 + 1) * B) (hD : 0 ≤ D) (hd0 : 0 ≤ d0) :
    F * ((t + 6) * (lNb + Λ) + EP) + t * J * ℓ + (t + 1) * (d0 + D) * L ≤
      (F * ((T + 6) * (T + 1 + κ) + Es) + (T + 1) * (d0 + 1) * L) * B + T * J * ℓ := by
  have h1 : (t + 6) * (lNb + Λ) ≤ (T + 6) * (T + 1 + κ) * B := by
    have : lNb + Λ ≤ (T + 1 + κ) * B := by nlinarith
    calc (t + 6) * (lNb + Λ) ≤ (T + 6) * ((T + 1 + κ) * B) :=
          mul_le_mul (by linarith) this (by positivity) (by linarith)
      _ = _ := by ring
  have h2 : F * ((t + 6) * (lNb + Λ) + EP) ≤ F * ((T + 6) * (T + 1 + κ) + Es) * B := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 hEP) hF
    nlinarith
  have h3 : t * J * ℓ ≤ T * J * ℓ := by
    have : 0 ≤ J * ℓ := mul_nonneg hJ hℓ
    nlinarith
  have h4 : (t + 1) * (d0 + D) * L ≤ (T + 1) * (d0 + 1) * L * B := by
    have : (t + 1) * (d0 + D) ≤ (T + 1) * ((d0 + 1) * B) :=
      mul_le_mul (by linarith) hd (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right this hL
    nlinarith
  nlinarith

lemma arith_err {Kv δ μ B G J ρ T ℓ n err : ℝ} (hKv : 0 ≤ Kv) (hδv : Kv * δ ≤ μ / 2)
    (hB : B ≤ δ * G) (hJ : J ≤ ρ * (n * G)) (hρ : ρ * (2 * (T + 1) * ℓ) = μ) (hG : 0 < G)
    (hn : 1 ≤ n) (hμ : 0 < μ) (hT : 0 ≤ T) (hℓ : 0 < ℓ)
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
    have e : (T * ℓ * ρ) * (2 * (T + 1)) = T * μ := by rw [← hρ]; ring
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ 2 * (T + 1))
    nlinarith
  have hnG0 : 0 < n * G := by positivity
  have h4 : (T * ℓ * ρ) * (n * G) < μ / 2 * (n * G) := mul_lt_mul_of_pos_right h3 hnG0
  linarith

lemma arith_vanish {err e G L n ℓ c μ : ℝ} (herr : err < μ * (n * G)) (he : e ≤ c * n)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hn : 0 ≤ n) (hm : μ ≤ L - ℓ - c * L) :
    err + e * G * L < n * G * (L - ℓ) := by
  have h1 := mul_le_mul_of_nonneg_right he (mul_nonneg hG hL)
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hn hG)
  nlinarith

lemma arith_omega {KΩ δ B G ℓ Ω target : ℝ} (hKΩ : 0 ≤ KΩ) (hδ : KΩ * δ ≤ ℓ / 4)
    (hB : B ≤ δ * G) (hΩ : Ω ≤ KΩ * B) (ht : ℓ / 2 * G ≤ target) (hG : 0 < G) (hℓ : 0 < ℓ) :
    Ω < target := by
  have h1 : KΩ * B ≤ ℓ / 4 * G := by
    calc KΩ * B ≤ KΩ * (δ * G) := mul_le_mul_of_nonneg_left hB hKΩ
      _ = (KΩ * δ) * G := by ring
      _ ≤ ℓ / 4 * G := mul_le_mul_of_nonneg_right hδ hG.le
  have : ℓ / 4 * G < ℓ / 2 * G := by nlinarith
  linarith

lemma arith_Ω {Λs F n Λ d0 L B Es κ T : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) (hd0 : 0 ≤ d0)
    (hT : 0 ≤ T) (hB1 : 1 ≤ B) (hnB : n ≤ B) (hΛ : Λ ≤ κ * B)
    (hΛs : Λs = 2 * F * Es * B + F * κ * B + L * B) :
    20 * (T + 1) ^ 3 * (Λs + F * n) + F * Λ + d0 * L ≤
      (20 * (T + 1) ^ 3 * (2 * F * Es + F * κ + L + F) + F * κ + d0 * L) * B := by
  have e1 : Λs + F * n ≤ (2 * F * Es + F * κ + L + F) * B := by
    have := mul_le_mul_of_nonneg_left hnB hF
    rw [hΛs]; nlinarith
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ 20 * (T + 1) ^ 3)
  have e3 := mul_le_mul_of_nonneg_left hΛ hF
  have e4 : d0 * L ≤ d0 * L * B := by
    have : 0 ≤ d0 * L := mul_nonneg hd0 hL
    nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The core contradiction for `M > α²`. -/
theorem core_M2 (α : K) (w0 : InfinitePlace K) (hα1 : 1 < w0 α)
    (hM2 : 2 * log (w0 α) < logM α) (κ : ℝ) (hκ : 0 ≤ κ) (d0 : ℕ) :
    ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (cd : CoreData K) (I : IntData cd), cd.α = α →
      cd.w0 = w0 → cd.d0 = d0 → cd.Λ ≤ κ * (cd.D + 1) → log I.Hg ≤ κ * (cd.D + 1) →
      log I.Hd ≤ κ * (cd.D + 1) → 1 ≤ cd.w0 (cd.f.eval cd.x - cd.y) →
      ((cd.n + cd.D + 1 : ℕ) : ℝ) ≤ δ * cd.G → (cd.J : ℝ) ≤ ρ * (cd.n * cd.G) → False := by
  obtain ⟨Cs, hCs, hAux⟩ := exists_aux_core (K := K)
  obtain ⟨L, hL_def⟩ : ∃ L, L = logM α := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ, ℓ = log (w0 α) := ⟨_, rfl⟩
  rw [← hL_def, ← hℓ_def] at hM2
  have hℓ : 0 < ℓ := by rw [hℓ_def]; exact log_pos hα1
  have hL : 0 < L := by linarith
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = (L - 2 * ℓ) / 4 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμ_def]; linarith
  obtain ⟨c1, hc1_def⟩ : ∃ c1 : ℝ, c1 = 3 / 4 - ℓ / (2 * L) := ⟨_, rfl⟩
  obtain ⟨c2, hc2_def⟩ : ∃ c2 : ℝ, c2 = ℓ / (2 * L) := ⟨_, rfl⟩
  have hc2L : c2 * L = ℓ / 2 := by rw [hc2_def]; field_simp
  have hc1L : c1 * L = 3 / 4 * L - ℓ / 2 := by
    have h : ℓ / (2 * L) * L = ℓ / 2 := by field_simp
    rw [hc1_def, sub_mul, h]
  have hc2_0 : 0 ≤ c2 := by rw [hc2_def]; positivity
  have hc2_le : c2 ≤ 1 := by
    rw [hc2_def, div_le_iff₀ (by positivity)]; linarith
  have hq4 : ℓ / (2 * L) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc1_le : c1 ≤ 1 := by
    rw [hc1_def]; have : 0 ≤ ℓ / (2 * L) := by positivity
    linarith
  have hc1_0 : 0 ≤ c1 := by rw [hc1_def]; linarith
  have h2c1 : (2 * c1 - 1) * L = 2 * μ := by
    have : (2 * c1 - 1) * L = 2 * (c1 * L) - L := by ring
    rw [this, hc1L, hμ_def]; ring
  obtain ⟨t2, ht2_def⟩ : ∃ t2 : ℕ, t2 = ⌈4 * L / ℓ⌉₊ := ⟨_, rfl⟩
  have ht2r : 4 * L / ℓ ≤ t2 := by rw [ht2_def]; exact Nat.le_ceil _
  have ht2_1 : 1 ≤ t2 := by
    have : (1 : ℝ) ≤ 4 * L / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    exact_mod_cast this.trans ht2r
  have ht2c2 : 2 ≤ ((t2 : ℝ) + 1) * c2 := by
    have e : 4 * L / ℓ * c2 = 2 := by rw [hc2_def]; field_simp; ring
    have := mul_le_mul_of_nonneg_right ht2r hc2_0
    nlinarith
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = L / (2 * μ) + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR_def]; positivity
  have hR1' : 1 ≤ R := by rw [hR_def]; have : 0 ≤ L / (2 * μ) := by positivity
                          linarith
  have hRμ : 1 ≤ R * ((2 * μ) / L) := by
    have e : L / (2 * μ) * ((2 * μ) / L) = 1 := by field_simp
    rw [hR_def, add_mul, e]
    have : 0 ≤ 1 * ((2 * μ) / L) := by positivity
    linarith
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ, F = (Module.finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := by rw [hF_def]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨lC, hlC_def⟩ : ∃ lC, lC = log (max 1 Cs) := ⟨_, rfl⟩
  have hlC : 0 ≤ lC := by rw [hlC_def]; exact log_nonneg (le_max_left _ _)
  obtain ⟨Es, hEs_def⟩ : ∃ Es : ℝ, Es = (1 + R) * lC + R * (t2 + 1) * (2 + 2 * κ) :=
    ⟨_, rfl⟩
  have hEs : 0 ≤ Es := by rw [hEs_def]; positivity
  obtain ⟨Kv, hKv_def⟩ : ∃ Kv : ℝ,
      Kv = F * ((t2 + 6) * (t2 + 1 + κ) + Es) + (t2 + 1) * (d0 + 1) * L := ⟨_, rfl⟩
  have hKv : 0 < Kv := by rw [hKv_def]; positivity
  obtain ⟨KΩ, hKΩ_def⟩ : ∃ KΩ : ℝ,
      KΩ = 20 * ((t2 : ℝ) + 1) ^ 3 * (2 * F * Es + F * κ + L + F) + F * κ + d0 * L := ⟨_, rfl⟩
  have hKΩ : 0 < KΩ := by rw [hKΩ_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (μ / (2 * Kv)) (ℓ / (4 * KΩ)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; exact lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = μ / (2 * ((t2 : ℝ) + 1) * ℓ) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  have hρe : ρ * (2 * ((t2 : ℝ) + 1) * ℓ) = μ := by rw [hρ_def]; field_simp
  have hδv : Kv * δ ≤ μ / 2 := by
    have := min_le_left (μ / (2 * Kv)) (ℓ / (4 * KΩ))
    rw [← hδ_def] at this
    calc Kv * δ ≤ Kv * (μ / (2 * Kv)) := mul_le_mul_of_nonneg_left this hKv.le
      _ = μ / 2 := by field_simp
  have hδΩ : KΩ * δ ≤ ℓ / 4 := by
    have := min_le_right (μ / (2 * Kv)) (ℓ / (4 * KΩ))
    rw [← hδ_def] at this
    calc KΩ * δ ≤ KΩ * (ℓ / (4 * KΩ)) := mul_le_mul_of_nonneg_left this hKΩ.le
      _ = ℓ / 4 := by field_simp
  refine ⟨δ, hδ, ρ, hρ, ?_⟩
  intro cd I hα hw hd0 hΛ hlg hld hgap hB hJ
  subst hα hw hd0
  have hn := cd.hn
  obtain ⟨n, hn_def⟩ : ∃ n, n = cd.n := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = cd.G := ⟨_, rfl⟩
  rw [← hn_def] at hn hB hJ
  rw [← hG_def] at hB hJ
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ((n + cd.D + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hB_def] at hB
  have hB1 : 1 ≤ B := by rw [hB_def]; exact_mod_cast (by omega : 1 ≤ n + cd.D + 1)
  have hG : 0 < (G : ℝ) := by
    by_contra h; push Not at h
    have : δ * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛB : cd.Λ ≤ κ * B := hΛ.trans (mul_le_mul_of_nonneg_left (by
    rw [hB_def]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hκ)
  have hDB : (cd.D : ℝ) ≤ B := by rw [hB_def]; push_cast; linarith
  have hnB : (n : ℝ) ≤ B := by
    rw [hB_def]; push_cast; linarith [(Nat.cast_nonneg cd.D : (0:ℝ) ≤ _)]
  -- the two degrees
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
  have hc1pos : 2 * μ / L * n ≤ (2 * c1 - 1) * n := by
    rw [← h2c1]; field_simp; rfl
  have hq1r' : 2 * μ / L * n ≤ (((1 + 1) * (e1 + 1) : ℕ) : ℝ) - n := by
    push_cast; linarith
  have hq1 : n < (1 + 1) * (e1 + 1) := by
    have : (0:ℝ) < 2 * μ / L * n := by positivity
    have : (n : ℝ) < (((1 + 1) * (e1 + 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hq2r' : (n : ℝ) ≤ (((t2 + 1) * (e2 + 1) : ℕ) : ℝ) - n := by
    push_cast
    have : ((t2 : ℝ) + 1) * (c2 * n) ≤ ((t2 : ℝ) + 1) * (e2 + 1) :=
      mul_le_mul_of_nonneg_left he2r'.le (by positivity)
    have : 2 * (n : ℝ) ≤ ((t2 : ℝ) + 1) * c2 * n := mul_le_mul_of_nonneg_right ht2c2 (by positivity)
    linarith
  have hq2 : n < (t2 + 1) * (e2 + 1) := by
    have : (n : ℝ) < (((t2 + 1) * (e2 + 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hR1 : (n : ℝ) / (((1 + 1) * (e1 + 1) : ℕ) - n) ≤ R := by
    have hpos : (0 : ℝ) < (((1 + 1) * (e1 + 1) : ℕ) : ℝ) - n := by
      have : (0:ℝ) < 2 * μ / L * n := by positivity
      linarith
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hq1r' hR0
    have h2 : (n : ℝ) ≤ R * (2 * μ / L * n) := by
      have := mul_le_mul_of_nonneg_right hRμ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith
    linarith
  have hR2 : (n : ℝ) / (((t2 + 1) * (e2 + 1) : ℕ) - n) ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hq2r' hR0
    have : (n : ℝ) ≤ R * n := le_mul_of_one_le_left (Nat.cast_nonneg _) hR1'
    linarith
  obtain ⟨P1, hP1, hA1, hH1⟩ := hAux cd I 1 e1 R (hn_def ▸ hq1) (hn_def ▸ he1n) hR0
    (by rw [← hn_def]; exact hR1)
  obtain ⟨P2, hP2, hA2, hH2⟩ := hAux cd I t2 e2 R (hn_def ▸ hq2) (hn_def ▸ he2n) hR0
    (by rw [← hn_def]; exact hR2)
  -- Siegel exponents
  have hE1 : sEP Cs R 1 e1 cd.n I.Hg I.Hd ≤ Es * B := by
    rw [← hn_def, hEs_def, hlC_def, hB_def]
    have := sEP_le (Cs := Cs) hR0 hκ ht2_1 he1n hn I.hHg I.hHd hlg hld
    push_cast at this ⊢; exact this
  have hE2 : sEP Cs R t2 e2 cd.n I.Hg I.Hd ≤ Es * B := by
    rw [← hn_def, hEs_def, hlC_def, hB_def]
    have := sEP_le (Cs := Cs) (t := t2) (T := t2) hR0 hκ le_rfl he2n hn I.hHg I.hHd hlg hld
    push_cast at this ⊢; exact this
  -- error terms
  have hdD : (cd.d0 : ℝ) + cd.D ≤ ((cd.d0 : ℝ) + 1) * B := by nlinarith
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
    exact arith_err hKv.le hδv hB hJ hρe hG hn1 hμ (Nat.cast_nonneg _) hℓ h
  -- equation (6) for both
  have hv1 : ev2 P1 cd.x cd.y = 0 := by
    refine cd.vanish_zero hA1 ?_
    rw [← hL_def, ← hℓ_def, ← hF_def, ← hn_def, ← hG_def]
    have h := hErr 1 _ (by omega) hA1.hEP hE1
    have hm : μ ≤ L - ℓ - c1 * L := by rw [hc1L, hμ_def]; linarith
    have := arith_vanish h he1r hG.le hL.le (Nat.cast_nonneg _) hm
    rw [← hn_def] at this
    push_cast at this ⊢
    linarith
  have hv2 : ev2 P2 cd.x cd.y = 0 := by
    refine cd.vanish_zero hA2 ?_
    rw [← hL_def, ← hℓ_def, ← hF_def, ← hn_def, ← hG_def]
    have h := hErr t2 _ le_rfl hA2.hEP hE2
    have hm : μ ≤ L - ℓ - c2 * L := by rw [hc2L, hμ_def]; linarith
    have := arith_vanish h he2r hG.le hL.le (Nat.cast_nonneg _) hm
    rw [← hn_def] at this
    push_cast at this ⊢
    linarith
  -- heights
  obtain ⟨Λs, hΛs_def⟩ : ∃ Λs : ℝ, Λs = 2 * F * Es * B + F * κ * B + L * B := ⟨_, rfl⟩
  have hFE : ∀ E : ℝ, E ≤ Es * B → F * E ≤ Λs := by
    intro E hE
    have := mul_le_mul_of_nonneg_left hE (by linarith : (0:ℝ) ≤ F)
    have : 0 ≤ F * κ * B := by positivity
    have : 0 ≤ L * B := by positivity
    have : 0 ≤ F * Es * B := by positivity
    rw [hΛs_def]; linarith
  have hHf : HtLe cd.f Λs := cd.htLe_f.mono (by
    rw [← hF_def, ← hL_def]
    have := mul_le_mul_of_nonneg_left hΛB (by linarith : (0:ℝ) ≤ F)
    have := mul_le_mul_of_nonneg_right hDB hL.le
    have : 0 ≤ 2 * F * Es * B := by positivity
    rw [hΛs_def]; linarith)
  have hΩ : 20 * ((t2 : ℝ) + 1) ^ 3 * (Λs + F * n) + F * cd.Λ + cd.d0 * L ≤ KΩ * B := by
    rw [hKΩ_def]
    exact arith_Ω (by linarith) hL.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB1 hnB hΛB hΛs_def
  -- the linear contradiction
  refine cd.linear_contra (t2 := t2) (e2 := e2) (N := n) (Λs := Λs) hP1 hA1.hP hv1 hP2 hA2.hP hv2
    (fun j => (hA1.he j).trans (hn_def ▸ he1n)) hA2.he (hn_def ▸ he2n)
    (by have := cd.hfdeg; omega) (hn_def ▸ hn)
    (fun j => (hH1 j).mono (by rw [← hF_def]; exact hFE _ hE1))
    (fun j => (hH2 j).mono (by rw [← hF_def]; exact hFE _ hE2)) hHf hgap ?_ ?_
  · rw [← hL_def, ← hℓ_def, ← hF_def, ← hG_def]
    refine arith_omega hKΩ.le hδΩ hB hΩ ?_ hG hℓ
    have : ℓ / 2 ≤ L - ℓ := by linarith
    calc ℓ / 2 * G ≤ (L - ℓ) * G := mul_le_mul_of_nonneg_right this hG.le
      _ = G * (L - ℓ) := by ring
  · rw [← hL_def, ← hℓ_def, ← hF_def, ← hG_def, ← hn_def]
    refine arith_omega hKΩ.le hδΩ hB hΩ ?_ hG hℓ
    have h1 : (e2 : ℝ) * L ≤ n * (ℓ / 2) := by
      have := mul_le_mul_of_nonneg_right he2r hL.le
      have e : c2 * n * L = n * (c2 * L) := by ring
      rw [e, hc2L] at this; exact this
    have h2 := mul_le_mul_of_nonneg_right hn1 (by linarith : (0:ℝ) ≤ ℓ / 2)
    have : ℓ / 2 ≤ n * ℓ - e2 * L := by linarith
    calc ℓ / 2 * G ≤ (n * ℓ - e2 * L) * G := mul_le_mul_of_nonneg_right this hG.le
      _ = G * (n * ℓ - e2 * L) := by ring

end Astra.Fourier
