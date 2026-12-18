import Astra.Fourier.Height

/-!
# Root bound and Gelfond's inequality

* `abv_root_le`: the local Cauchy bound `max(1,|ξ|_v) · |lead p|_v ≤ cf_v(deg p) · ‖p‖_v` for a
  root `ξ` of `p ≠ 0`.
* `HtLe.logHeight_root_le`: summed with the product formula, `h(ξ) ≤ 2Λ + [K:ℚ] log deg p`
  (first bullet of Section 4 of the manuscript).
* `HtLe.of_dvd`: **Gelfond's inequality** for a factor: if `p = g q`, `p ≠ 0`, then
  `H(q) ≤ H(p) + H(g) + [K:ℚ] (deg p · log 2 + log (deg p + 1))`.  At the archimedean places
  this uses the Mahler measure (`mahlerMeasure_mul`, Mignotte's coefficient bound); at the
  finite places the multiplicativity of the Gauss norm.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma natDegree_pos_of_root {p : K[X]} (hp : p ≠ 0) {ξ : K} (hξ : p.eval ξ = 0) :
    1 ≤ p.natDegree := by
  by_contra h
  push Not at h
  have h0 : p.natDegree = 0 := by omega
  have := eq_C_of_natDegree_eq_zero h0
  rw [this, eval_C] at hξ
  apply hp; rw [this, hξ, map_zero]

/-- Local Cauchy bound for a root. -/
lemma abv_root_le (v : AbsoluteValue K ℝ) {p : K[X]} (hp : p ≠ 0) {ξ : K} (hξ : p.eval ξ = 0) :
    max 1 (v ξ) * v p.leadingCoeff ≤ cf v p.natDegree * pnorm v p := by
  set d := p.natDegree with hd_def
  have hd : 1 ≤ d := natDegree_pos_of_root hp hξ
  have hl : v p.leadingCoeff ≤ pnorm v p := le_pnorm v p d
  rcases le_or_gt (v ξ) 1 with h1 | h1
  · rw [max_eq_left h1, one_mul]
    exact hl.trans (le_mul_of_one_le_left (pnorm_nonneg _ _) (one_le_cf v hd))
  · rw [max_eq_right h1.le]
    have hs := eval_eq_sum_range (p := p) ξ
    rw [Finset.sum_range_succ, hξ] at hs
    have hlead : p.leadingCoeff * ξ ^ d = -(∑ i ∈ Finset.range d, p.coeff i * ξ ^ i) := by
      rw [leadingCoeff]; linear_combination -hs
    have hB : 0 ≤ pnorm v p * v ξ ^ (d - 1) := mul_nonneg (pnorm_nonneg _ _) (by positivity)
    have hsum := abv_sum_le_cf v (Finset.range d) (fun i => p.coeff i * ξ ^ i) hB
      (fun i hi => by
        rw [map_mul, map_pow]
        have hi' : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        exact mul_le_mul (le_pnorm v p i) (pow_le_pow_right₀ h1.le hi') (by positivity)
          (pnorm_nonneg _ _))
    rw [Finset.card_range] at hsum
    have h2 := congrArg v hlead
    rw [map_neg_eq_map, map_mul, map_pow] at h2
    rw [← h2] at hsum
    have hpow : v ξ ^ d = v ξ * v ξ ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at hsum
    have hpos : 0 < v ξ ^ (d - 1) := by positivity
    have : (v ξ * v p.leadingCoeff) * v ξ ^ (d - 1) ≤
        (cf v d * pnorm v p) * v ξ ^ (d - 1) := by nlinarith
    have := le_of_mul_le_mul_right this hpos
    linarith

/-- The root bound, summed over places. -/
lemma HtLe.logHeight_root_le {p : K[X]} {Λ : ℝ} (h : HtLe p Λ) (hp : p ≠ 0) {ξ : K}
    (hξ : p.eval ξ = 0) :
    Height.logHeight₁ ξ ≤ 2 * Λ + Module.finrank ℚ K * log p.natDegree := by
  have hd := natDegree_pos_of_root hp hξ
  have hl0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hlogd : 0 ≤ log (p.natDegree : ℝ) := log_nonneg (by exact_mod_cast hd)
  have hhl : Height.logHeight₁ p.leadingCoeff ≤ Λ := h.coeff _
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := h
  -- local bound: `log⁺ |ξ|_v ≤ log cf + b_v + log⁺ |l⁻¹|_v`
  have hloc : ∀ (v : AbsoluteValue K ℝ) (b : ℝ), pnorm v p ≤ exp b →
      log⁺ (v ξ) ≤ log (cf v p.natDegree) + b + log⁺ (v p.leadingCoeff⁻¹) := by
    intro v b hb
    have hr := abv_root_le v hp hξ
    have hlv : 0 < v p.leadingCoeff := v.pos hl0
    have hcf := cf_pos v hd
    rw [posLog_eq_log_max_one (v.nonneg _)]
    have hm : max 1 (v ξ) ≤ cf v p.natDegree * exp b * v p.leadingCoeff⁻¹ := by
      rw [map_inv₀]
      rw [le_div_iff₀ hlv |>.symm.trans (by rw [div_eq_mul_inv])] at hr
      · exact hr.trans (by gcongr)
    have hm' := Real.log_le_log (by positivity) hm
    have hli : 0 < v p.leadingCoeff⁻¹ := v.pos (inv_ne_zero hl0)
    rw [log_mul (mul_pos hcf (exp_pos _)).ne' hli.ne', log_mul hcf.ne' (exp_pos _).ne',
      log_exp] at hm'
    have : log (v p.leadingCoeff⁻¹) ≤ log⁺ (v p.leadingCoeff⁻¹) := by
      unfold Real.posLog; exact le_max_right _ _
    linarith
  rw [logHeight₁_eq_psum]
  have hsl := posLog_support_finite (K := K) p.leadingCoeff⁻¹
  calc psum (fun w => log⁺ (w ξ)) (fun v => log⁺ (v ξ))
      ≤ psum (fun w => bi w + log⁺ (w p.leadingCoeff⁻¹) + log p.natDegree)
          (fun v => bf v + log⁺ (v p.leadingCoeff⁻¹)) := by
        refine psum_mono (fun w => ?_) (fun v => ?_) (posLog_support_finite ξ)
          (support_add_finite h3 hsl)
        · have := hloc w.1 (bi w) (h4 w)
          change log⁺ (w ξ) ≤ log (cf w.1 _) + bi w + log⁺ (w p.leadingCoeff⁻¹) at this
          have hc : log (cf w.1 p.natDegree) ≤ log p.natDegree :=
            log_cf_le w.1 le_rfl hd
          change log⁺ (w ξ) ≤ _
          linarith
        · have := hloc v.1 (bf v) (h5 v)
          rw [cf_of_nonarch (CoreData.finitePlace_nonarch v), log_one] at this
          change log⁺ (v ξ) ≤ 0 + bf v + log⁺ (v p.leadingCoeff⁻¹) at this
          change log⁺ (v ξ) ≤ _
          linarith
    _ = psum bi bf + psum (fun w => log⁺ (w p.leadingCoeff⁻¹)) (fun v => log⁺ (v p.leadingCoeff⁻¹))
          + Module.finrank ℚ K * log p.natDegree := psum_add_const _ _ _ _ _ h3 hsl
    _ ≤ Λ + Λ + Module.finrank ℚ K * log p.natDegree := by
        rw [← logHeight₁_eq_psum, Height.logHeight₁_inv]
        linarith
    _ = _ := by ring

/-! ### Gelfond's inequality -/

lemma pnorm_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) : pnorm v p = p.gaussNorm v 1 := by
  refine le_antisymm (pnorm_le v (p.gaussNorm_nonneg v zero_le_one) (fun i => ?_)) ?_
  · simpa using p.le_gaussNorm v zero_le_one i
  · obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]; exact le_pnorm v p i

lemma pnorm_mul_fin (v : FinitePlace K) (g q : K[X]) :
    pnorm v.1 (g * q) = pnorm v.1 g * pnorm v.1 q := by
  rw [pnorm_eq_gaussNorm, pnorm_eq_gaussNorm, pnorm_eq_gaussNorm]
  exact gaussNorm_mul (CoreData.finitePlace_nonarch v) one_pos g q

lemma pnorm_dvd_fin (v : FinitePlace K) {p g q : K[X]} (hpq : p = g * q) :
    pnorm v.1 q * v g.leadingCoeff ≤ pnorm v.1 p := by
  rw [hpq, pnorm_mul_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_pnorm v.1 g _) (pnorm_nonneg _ _)

lemma pnorm_dvd_inf (w : InfinitePlace K) {p g q : K[X]} (hpq : p = g * q) (hp : p ≠ 0) :
    pnorm w.1 q * w g.leadingCoeff ≤
      2 ^ p.natDegree * (p.natDegree + 1) * pnorm w.1 p := by
  set φ := w.embedding
  have hinj : Function.Injective φ := φ.injective
  have hg : g ≠ 0 := by rintro rfl; simp at hpq; exact hp hpq
  have hq : q ≠ 0 := by rintro rfl; simp at hpq; exact hp hpq
  have hnorm : ∀ a : K, ‖φ a‖ = w a := fun a => InfinitePlace.norm_embedding_eq w a
  have hmul : p.map φ = g.map φ * q.map φ := by rw [hpq, Polynomial.map_mul]
  have hM := mahlerMeasure_mul (g.map φ) (q.map φ)
  rw [← hmul] at hM
  have hlg : w g.leadingCoeff ≤ (g.map φ).mahlerMeasure := by
    rw [← hnorm, ← leadingCoeff_map_of_injective hinj]
    exact leadingCoeff_le_mahlerMeasure _
  have hMp : (p.map φ).mahlerMeasure ≤ (p.natDegree + 1) * pnorm w.1 p := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ n ∈ (p.map φ).support, ‖(p.map φ).coeff n‖
        ≤ ∑ _n ∈ (p.map φ).support, pnorm w.1 p := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          rw [coeff_map, hnorm]; exact le_pnorm w.1 p n
      _ = (p.map φ).support.card * pnorm w.1 p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.natDegree + 1) * pnorm w.1 p := by
          refine mul_le_mul_of_nonneg_right ?_ (pnorm_nonneg _ _)
          have := (p.map φ).card_supp_le_succ_natDegree
          rw [natDegree_map_eq_of_injective hinj] at this
          exact_mod_cast this
  have hdq : q.natDegree ≤ p.natDegree := by
    rw [hpq, natDegree_mul hg hq]; omega
  have hMq0 : 0 ≤ (q.map φ).mahlerMeasure := mahlerMeasure_nonneg _
  have hcoef : ∀ i, w (q.coeff i) ≤ 2 ^ p.natDegree * (q.map φ).mahlerMeasure := by
    intro i
    rw [← hnorm, ← coeff_map]
    refine (norm_coeff_le_choose_mul_mahlerMeasure i _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hMq0
    rw [natDegree_map_eq_of_injective hinj]
    have h1 := Nat.choose_le_two_pow q.natDegree i
    have h2 : 2 ^ q.natDegree ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by norm_num) hdq
    exact_mod_cast h1.trans h2
  have hpq' : pnorm w.1 q ≤ 2 ^ p.natDegree * (q.map φ).mahlerMeasure :=
    pnorm_le w.1 (by positivity) hcoef
  calc pnorm w.1 q * w g.leadingCoeff
      ≤ (2 ^ p.natDegree * (q.map φ).mahlerMeasure) * (g.map φ).mahlerMeasure :=
        mul_le_mul hpq' hlg (by positivity) (by positivity)
    _ = 2 ^ p.natDegree * (p.map φ).mahlerMeasure := by rw [hM]; ring
    _ ≤ 2 ^ p.natDegree * ((p.natDegree + 1) * pnorm w.1 p) :=
        mul_le_mul_of_nonneg_left hMp (by positivity)
    _ = _ := by ring

lemma two_pow_mul_le_exp (N : ℕ) : (2 : ℝ) ^ N * (N + 1) ≤ exp (2 * N) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have h1 : (2 : ℝ) ^ N ≤ exp N := by
    calc (2 : ℝ) ^ N ≤ exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h2 N
      _ = exp N := by rw [← exp_nat_mul, mul_one]
  have h3 : (N : ℝ) + 1 ≤ exp N := by have := add_one_le_exp (N : ℝ); linarith
  calc (2 : ℝ) ^ N * (N + 1) ≤ exp N * exp N := mul_le_mul h1 h3 (by positivity) (exp_pos _).le
    _ = exp (2 * N) := by rw [← exp_add]; ring_nf

/-- **Gelfond's inequality** for a factor: `p = g q`, `p ≠ 0`, `deg p ≤ N`. -/
lemma HtLe.of_dvd {p g q : K[X]} {Λp Λg : ℝ} {N : ℕ} (hpq : p = g * q) (hp : p ≠ 0)
    (hN : p.natDegree ≤ N) (hP : HtLe p Λp) (hl : Height.logHeight₁ g.leadingCoeff ≤ Λg) :
    HtLe q (Λp + Λg + Module.finrank ℚ K * (2 * N)) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hpq; exact hp hpq
  have hl0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := hP
  have hcN : (2 : ℝ) ^ p.natDegree * (p.natDegree + 1) ≤ exp (2 * N) := by
    refine le_trans ?_ (two_pow_mul_le_exp N)
    have : (p.natDegree : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hN) (by linarith) (by positivity)
      (by positivity)
  have hc0 : (0 : ℝ) ≤ 2 * N := by positivity
  have hsl := posLog_support_finite (K := K) g.leadingCoeff⁻¹
  refine ⟨fun w => bi w + log⁺ (w g.leadingCoeff⁻¹) + 2 * N,
    fun v => bf v + log⁺ (v g.leadingCoeff⁻¹),
    fun w => by have := h1 w; have : 0 ≤ log⁺ (w g.leadingCoeff⁻¹) := posLog_nonneg; positivity,
    fun v => add_nonneg (h2 v) posLog_nonneg, support_add_finite h3 hsl, ?_, ?_, ?_⟩
  · intro w
    have hlw : 0 < w g.leadingCoeff := w.1.pos hl0
    have h := pnorm_dvd_inf w hpq hp
    have hq : pnorm w.1 q ≤ 2 ^ p.natDegree * (p.natDegree + 1) * pnorm w.1 p *
        w g.leadingCoeff⁻¹ := by
      rw [map_inv₀, ← div_eq_mul_inv, le_div_iff₀ hlw]; exact h
    refine hq.trans ?_
    rw [exp_add, exp_add]
    have e1 : w g.leadingCoeff⁻¹ ≤ exp (log⁺ (w g.leadingCoeff⁻¹)) :=
      le_exp_posLog (w.1.nonneg g.leadingCoeff⁻¹)
    have := h4 w
    have := pnorm_nonneg w.1 p
    calc 2 ^ p.natDegree * (p.natDegree + 1) * pnorm w.1 p * w g.leadingCoeff⁻¹
        ≤ exp (2 * N) * exp (bi w) * exp (log⁺ (w g.leadingCoeff⁻¹)) := by gcongr
      _ = _ := by ring
  · intro v
    have hlv : 0 < v g.leadingCoeff := v.1.pos hl0
    have h := pnorm_dvd_fin v hpq
    have hq : pnorm v.1 q ≤ pnorm v.1 p * v g.leadingCoeff⁻¹ := by
      rw [map_inv₀, ← div_eq_mul_inv, le_div_iff₀ hlv]; exact h
    refine hq.trans ?_
    rw [exp_add]
    have e1 := le_exp_posLog (v.1.nonneg g.leadingCoeff⁻¹)
    exact mul_le_mul (h5 v) e1 (by positivity) (exp_pos _).le
  · rw [psum_add_const _ _ _ _ _ h3 hsl, ← logHeight₁_eq_psum, Height.logHeight₁_inv]
    linarith

end Astra.Fourier
