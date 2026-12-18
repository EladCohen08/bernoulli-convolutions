import Astra.Fourier.LinearCore

/-!
# The core contradiction when `M > α²` (`K₁ = 1`)

`IntData` records the integrality of `f = g / d` needed for Siegel's lemma.  From Siegel we get
the auxiliary polynomials `P₁` (`t = 1`, `e₁ = ⌊c₁ n⌋`) and `P₂` (`t = t₂`, `e₂ = ⌊c₂ n⌋`),
equation (6) forces both to vanish at `(x, y)`, and `linear_contra` gives the contradiction.

The final statement `core_M2` produces constants `δ, ρ > 0` (depending only on `K`, `α`, the
place `w₀`, `κ`, `d₀`) such that no `CoreData` with `n + D + 1 ≤ δ G` and `J ≤ ρ n G`
(and the natural size bounds) exists.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

/-- Integrality data for `f`. -/
structure IntData (cd : CoreData K) where
  g : (𝓞 K)[X]
  d : 𝓞 K
  Hg : ℝ
  Hd : ℝ
  hd : d ≠ 0
  hHg : 1 ≤ Hg
  hHd : 1 ≤ Hd
  hgH : ∀ i, house ((g.coeff i : 𝓞 K) : K) ≤ Hg
  hdH : house ((d : 𝓞 K) : K) ≤ Hd
  hf : cd.f = Polynomial.C ((d : K)⁻¹) * toK g
  hgdeg : g.natDegree < cd.n

lemma log_siegel_le {Cs q n Hg Hd r : ℝ} {t : ℕ} (hCs : 0 ≤ Cs) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hg : 1 ≤ Hg) (hd : 1 ≤ Hd) (hr : 0 ≤ r) :
    log (max 1 (Cs * (Cs * q * (n * Hg * Hd) ^ t) ^ r)) ≤
      log (max 1 Cs) + r * (log (max 1 Cs) + log q + t * (log n + log Hg + log Hd)) := by
  set C' := max 1 Cs
  have hC' : 1 ≤ C' := le_max_left _ _
  have hA : 1 ≤ (n * Hg * Hd) ^ t := one_le_pow₀ (by
    have := one_le_mul_of_one_le_of_one_le hn hg
    exact one_le_mul_of_one_le_of_one_le this hd)
  have hbase : 1 ≤ C' * q * (n * Hg * Hd) ^ t := by
    have := mul_le_mul hC' hq zero_le_one (by linarith)
    nlinarith
  have h1 : Cs * (Cs * q * (n * Hg * Hd) ^ t) ^ r ≤ C' * (C' * q * (n * Hg * Hd) ^ t) ^ r := by
    have hb : Cs * q * (n * Hg * Hd) ^ t ≤ C' * q * (n * Hg * Hd) ^ t := by
      have : Cs ≤ C' := le_max_right _ _
      have : 0 ≤ q * (n * Hg * Hd) ^ t := by positivity
      nlinarith
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (by positivity) hb hr)
      (by positivity) (by linarith)
  have h2 : 1 ≤ C' * (C' * q * (n * Hg * Hd) ^ t) ^ r :=
    one_le_mul_of_one_le_of_one_le hC' (Real.one_le_rpow hbase hr)
  have h3 : max 1 (Cs * (Cs * q * (n * Hg * Hd) ^ t) ^ r) ≤
      C' * (C' * q * (n * Hg * Hd) ^ t) ^ r := max_le h2 h1
  refine (Real.log_le_log (by positivity) h3).trans (le_of_eq ?_)
  rw [log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]

/-- The Siegel bound exponent `EP`. -/
def sEP (Cs R : ℝ) (t e n : ℕ) (Hg Hd : ℝ) : ℝ :=
  log (max 1 Cs) + R * (log (max 1 Cs) + log (((t + 1) * (e + 1) : ℕ) : ℝ) +
    t * (log n + log Hg + log Hd))

/-- Auxiliary polynomials for `CoreData` with `AuxBound` and height bounds. -/
theorem exists_aux_core : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (cd : CoreData K) (I : IntData cd) (t e : ℕ)
    (R : ℝ), cd.n < (t + 1) * (e + 1) → e ≤ cd.n → 0 ≤ R →
    (cd.n : ℝ) / (((t + 1) * (e + 1) : ℕ) - cd.n) ≤ R →
    ∃ P : BiPoly K, P ≠ 0 ∧
      AuxBound cd P t e (sEP Cs R t e cd.n I.Hg I.Hd) ((t + 1) * (cd.n + 1)) ∧
      ∀ j, HtLe (P.coeff j) (Module.finrank ℚ K * sEP Cs R t e cd.n I.Hg I.Hd) := by
  obtain ⟨Cs, hCs, hS⟩ := exists_aux_poly (K := K)
  refine ⟨Cs, hCs, fun cd I t e R hq he hR0 hR => ?_⟩
  have hn := cd.hn
  obtain ⟨P, hP0, hPt, hPe, hdiv, hint, hhouse⟩ :=
    hS I.g I.d cd.n t e I.Hg I.Hd (by omega) hq I.hgdeg I.hd I.hHg I.hHd I.hgH I.hdH
  set q : ℕ := (t + 1) * (e + 1)
  set Bnd : ℝ := Cs * (Cs * (q : ℝ) * (cd.n * I.Hg * I.Hd) ^ t) ^
    ((cd.n : ℝ) / ((q : ℝ) - cd.n))
  set EP := sEP Cs R t e cd.n I.Hg I.Hd
  have hq1 : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ cd.n := by exact_mod_cast hn
  have hr0 : 0 ≤ (cd.n : ℝ) / ((q : ℝ) - cd.n) := by
    have : (cd.n : ℝ) < q := by exact_mod_cast hq
    exact div_nonneg (by positivity) (by linarith)
  have hBnd : log (max 1 Bnd) ≤ EP := by
    refine (log_siegel_le hCs hq1 hn1 I.hHg I.hHd hr0).trans ?_
    simp only [EP, sEP]
    have hlogs : 0 ≤ log (max 1 Cs) + log (q : ℝ) + t * (log cd.n + log I.Hg + log I.Hd) := by
      have := log_nonneg (le_max_left 1 Cs)
      have := log_nonneg hq1
      have := log_nonneg hn1
      have := log_nonneg I.hHg
      have := log_nonneg I.hHd
      positivity
    have := mul_le_mul_of_nonneg_right hR hlogs
    linarith
  have hEP0 : 0 ≤ EP := by
    simp only [EP, sEP]
    have := log_nonneg (le_max_left 1 Cs)
    have := log_nonneg hq1
    have := log_nonneg hn1
    have := log_nonneg I.hHg
    have := log_nonneg I.hHd
    positivity
  have hPI : ∀ (w : InfinitePlace K) j, pnorm w.1 (P.coeff j) ≤ exp EP := by
    intro w j
    have h1 : ∀ k, house ((P.coeff j).coeff k) ≤ max 1 Bnd := fun k =>
      (hhouse k j).trans (le_max_right _ _)
    refine (pnorm_le_of_house (by positivity) h1 w).trans ?_
    rw [← exp_log (by positivity : 0 < max 1 Bnd)]
    exact exp_le_exp.mpr hBnd
  have hPF : ∀ (v : FinitePlace K) j, pnorm v.1 (P.coeff j) ≤ 1 := by
    intro v j
    refine pnorm_le v.1 zero_le_one (fun k => ?_)
    obtain ⟨z, hz⟩ := hint k j
    rw [hz]; exact finitePlace_le_one_of_int v z
  refine ⟨P, hP0, ⟨hPt, hPe, by rw [I.hf]; exact hdiv, hEP0, hPI, hPF, ?_, ?_, ?_, ?_, ?_⟩,
    fun j => HtLe.of_bounds hEP0 (fun w => hPI w j) (fun v => hPF v j)⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · have : e + t * (cd.n - 1) + 1 ≤ cd.n + t * cd.n + 1 := by
      have : t * (cd.n - 1) ≤ t * cd.n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    nlinarith
  · nlinarith

/-! ### Bookkeeping -/

lemma log_le_self' {x : ℝ} (hx : 0 ≤ x) : log x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, log_zero]
  · have := Real.log_le_sub_one_of_pos h; linarith

lemma sEP_le {Cs R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 ≤ κ) {t e n T D : ℕ}
    (ht : t ≤ T) (he : e ≤ n) (hn : 1 ≤ n) {Hg Hd : ℝ} (hHg : 1 ≤ Hg) (hHd : 1 ≤ Hd)
    (hlg : log Hg ≤ κ * (D + 1)) (hld : log Hd ≤ κ * (D + 1)) :
    sEP Cs R t e n Hg Hd ≤
      ((1 + R) * log (max 1 Cs) + R * (T + 1) * (2 + 2 * κ)) * ((n + D + 1 : ℕ) : ℝ) := by
  unfold sEP
  set B : ℝ := ((n + D + 1 : ℕ) : ℝ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; exact_mod_cast (by omega : 1 ≤ n + D + 1)
  have hlC : 0 ≤ log (max 1 Cs) := log_nonneg (le_max_left _ _)
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hq : log (((t + 1) * (e + 1) : ℕ) : ℝ) ≤ (T + 1) * B := by
    refine (log_le_self' (Nat.cast_nonneg _)).trans ?_
    have : (t + 1) * (e + 1) ≤ (T + 1) * (n + D + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [hB]; exact_mod_cast this
  have hln : log (n : ℝ) ≤ B := (log_le_self' (Nat.cast_nonneg _)).trans
    (by rw [hB]; exact_mod_cast (by omega : n ≤ n + D + 1))
  have hDB : κ * ((D : ℝ) + 1) ≤ κ * B :=
    mul_le_mul_of_nonneg_left (by rw [hB]; push_cast; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
                                  linarith) hκ
  have h1 : (t : ℝ) * (log n + log Hg + log Hd) ≤ (T + 1) * ((1 + 2 * κ) * B) := by
    have e1 : log (n : ℝ) + log Hg + log Hd ≤ (1 + 2 * κ) * B := by nlinarith
    have e0 : 0 ≤ log (n : ℝ) + log Hg + log Hd := by
      have := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
      have := log_nonneg hHg; have := log_nonneg hHd; linarith
    calc (t : ℝ) * (log n + log Hg + log Hd) ≤ T * ((1 + 2 * κ) * B) :=
          mul_le_mul htT e1 e0 (Nat.cast_nonneg _)
      _ ≤ (T + 1) * ((1 + 2 * κ) * B) := by nlinarith
  have h2 : R * (log (max 1 Cs) + log (((t + 1) * (e + 1) : ℕ) : ℝ) +
      t * (log n + log Hg + log Hd)) ≤ R * log (max 1 Cs) + R * (T + 1) * (2 + 2 * κ) * B := by
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (log (max 1 Cs))) hq) h1) hR
    nlinarith
  have h3 : (1 + R) * log (max 1 Cs) ≤ (1 + R) * log (max 1 Cs) * B := by
    have : 0 ≤ (1 + R) * log (max 1 Cs) := by positivity
    nlinarith
  nlinarith

/-- Equation (6) in the form used: vanishing under a strict budget. -/
lemma CoreData.vanish_zero (cd : CoreData K) {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ}
    (hA : AuxBound cd P t e EP Nb)
    (h : Module.finrank ℚ K * ((t + 6) * (log Nb + cd.Λ) + EP) + t * cd.J * log (cd.w0 cd.α) +
      (t + 1) * (cd.d0 + cd.D) * logM cd.α + e * cd.G * logM cd.α <
        cd.n * cd.G * (logM cd.α - log (cd.w0 cd.α))) :
    ev2 P cd.x cd.y = 0 := by
  by_contra hne
  have := cd.vanish hA hne
  linarith

/-- The height of `f`. -/
lemma CoreData.htLe_f (cd : CoreData K) :
    HtLe cd.f (Module.finrank ℚ K * cd.Λ + cd.D * logM cd.α) := by
  refine ⟨fun _ => cd.Λ, fun v => cd.D * log⁺ (v cd.α⁻¹), fun _ => cd.hΛ,
    fun v => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg, posLog_α_support _ _, cd.hfI,
    fun v => ?_, ?_⟩
  · have := cd.hfF v
    rwa [max_one_pow_exp _ (by exact v.1.nonneg _ : (0:ℝ) ≤ v cd.α⁻¹)] at this
  · unfold psum
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * cd.Λ = Module.finrank ℚ K * cd.Λ := by
      rw [← Finset.sum_mul, sum_mult_real]
    rw [e1]
    have := finsum_d_posLog_le cd.α⁻¹ cd.D
    rw [logM_inv] at this
    linarith

end Astra.Fourier
