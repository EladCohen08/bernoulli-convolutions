import Astra.Fourier.Core

/-!
# Equation (6): forced vanishing of auxiliary polynomials at `(x, y)`

Local bounds at the five kinds of places, then the Liouville inequality `liouville_x`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma log_le_of_le_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ≤ b * c) :
    log a ≤ log b + log c := by
  have := Real.log_le_log ha h
  rwa [log_mul hb.ne' hc.ne'] at this

lemma log_cf_le (v : AbsoluteValue K ℝ) {k N : ℕ} (hk : k ≤ N) (hk1 : 1 ≤ k) :
    log (cf v k) ≤ log N := by
  refine Real.log_le_log (cf_pos v hk1) ?_
  refine (cf_le v k).trans ?_
  exact_mod_cast max_le (hk1.trans hk) hk

lemma log_max_one_le {a B : ℝ} (_ha : 0 ≤ a) (h : a ≤ exp B) (hB : 0 ≤ B) :
    log (max 1 a) ≤ B := by
  rw [log_le_iff_le_exp (by positivity)]
  exact max_le (one_le_exp hB) h

lemma log_nonneg_of_one_le_nat {N : ℕ} (h : 1 ≤ N) : 0 ≤ log (N : ℝ) :=
  log_nonneg (by exact_mod_cast h)

namespace CoreData

variable (C : CoreData K)

lemma log_αr_pos : 0 < log (C.w0 C.α) := log_pos C.hα1

lemma natDegree_Q {P : BiPoly K} {t e : ℕ} (hP : P.natDegree ≤ t)
    (he : ∀ j, (P.coeff j).natDegree ≤ e) {Q : K[X]} (hQ : P.eval C.f = X ^ C.n * Q) :
    Q.natDegree ≤ e + t * (C.n - 1) := by
  have h1 := natDegree_eval_le P hP he C.f (m := C.n - 1) (by have := C.hfdeg; omega)
  rw [hQ] at h1
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0, natDegree_X_pow] at h1
    omega

/-- `log |P(x,y)|` at the real place. -/
lemma vanish_w0 {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) :
    log (C.w0 (ev2 P C.x C.y)) ≤ 2 * log Nb + EP + t * C.Λ + t * C.J * log (C.w0 C.α) := by
  have h := abv_ev2_le C.w0.1 P hA.hP hA.he (hA.hPI C.w0) C.x C.y
  have hx1 : C.w0 C.x ≤ 1 := C.abv_x_le_one C.hα1.le
  have hmx : max 1 (C.w0.1 C.x) = 1 := max_eq_left hx1
  rw [hmx, one_pow, mul_one] at h
  have hpos := C.w0.1.pos hne
  have hNb : 1 ≤ Nb := le_trans (by omega) hA.hN1
  have hlogN := log_nonneg_of_one_le_nat hNb
  have hc1 := cf_pos C.w0.1 (n := t + 1) (by omega)
  have hc2 := cf_pos C.w0.1 (n := e + 1) (by omega)
  have hmy := one_le_max_one (C.w0.1 C.y)
  have h1 := log_le_of_le_mul hpos hc1 (by positivity) h
  have h2 : log (cf C.w0.1 (e + 1) * exp EP * max 1 (C.w0.1 C.y) ^ t) ≤
      log (cf C.w0.1 (e + 1)) + EP + t * log (max 1 (C.w0.1 C.y)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow]
  have h3 := log_cf_le C.w0.1 hA.hN1 (by omega)
  have h4 := log_cf_le C.w0.1 hA.hN2 (by omega)
  have h5 : log (max 1 (C.w0.1 C.y)) ≤ C.Λ + C.J * log (C.w0 C.α) := by
    refine log_max_one_le (C.w0.1.nonneg _) ?_ (by
      have := C.log_αr_pos; have := C.hΛ; positivity)
    refine C.hy0.trans (le_of_eq ?_)
    rw [exp_add, ← log_pow, exp_log (pow_pos (by linarith [C.hα1]) _)]
  have ht : (0 : ℝ) ≤ t := by positivity
  calc log (C.w0 (ev2 P C.x C.y))
      ≤ log (cf C.w0.1 (t + 1)) + (log (cf C.w0.1 (e + 1)) + EP +
          t * log (max 1 (C.w0.1 C.y))) := by
        refine h1.trans ?_
        have := h2
        linarith
    _ ≤ log Nb + (log Nb + EP + t * (C.Λ + C.J * log (C.w0 C.α))) := by
        gcongr
    _ = _ := by ring

lemma exp_mul_le {a b p q : ℝ} (ha : 0 ≤ a) (h1 : a ≤ exp p) (h2 : b ≤ exp q) :
    a * b ≤ exp (p + q) := by
  rw [exp_add]
  exact (mul_le_mul_of_nonneg_left h2 ha).trans (mul_le_mul_of_nonneg_right h1 (exp_pos q).le)

lemma pow_le_exp {a p : ℝ} (ha : 0 ≤ a) (h : a ≤ exp p) (k : ℕ) : a ^ k ≤ exp (k * p) := by
  calc a ^ k ≤ exp p ^ k := pow_le_pow_left₀ ha h k
    _ = exp (k * p) := by rw [← exp_nat_mul]

lemma cf_le_exp {v : AbsoluteValue K ℝ} {k N : ℕ} (hk : k ≤ N) (hk1 : 1 ≤ k) :
    cf v k ≤ exp (log N) := by
  rw [exp_log (by exact_mod_cast (hk1.trans hk))]
  refine (cf_le v k).trans ?_
  exact_mod_cast max_le (hk1.trans hk) hk

/-- The local bound on `𝒱` at an infinite place. -/
lemma vanish_V_inf {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) (w : InfinitePlace K) (hw : w ≠ C.w0) (hwα : 1 < w C.α) :
    log (w (ev2 P C.x C.y)) ≤ C.n * C.G * (-log (w C.α)) +
      ((t + 4) * log Nb + EP + (t + 1) * C.Λ) := by
  obtain ⟨Q, hQ⟩ := hA.hdiv
  have hdQ := C.natDegree_Q hA.hP hA.he hQ
  have hx1 : w C.x ≤ 1 := C.abv_x_le_one hwα.le
  have hNb : 1 ≤ Nb := le_trans (by omega) hA.hN1
  have hlogN := log_nonneg_of_one_le_nat hNb
  have hΛ := C.hΛ
  have hfdeg : C.f.natDegree ≤ C.n - 1 := by have := C.hfdeg; omega
  -- `|f(x)| ≤ Nb e^Λ`
  have hfx : max 1 (w.1 (C.f.eval C.x)) ≤ exp (log Nb + C.Λ) := by
    refine max_le (one_le_exp (by positivity)) ?_
    refine (abv_eval_le w.1 C.f hfdeg C.x).trans ?_
    rw [max_eq_left (show w.1 C.x ≤ 1 from hx1), one_pow, mul_one]
    exact exp_mul_le (cf_nonneg _ _) (cf_le_exp (by have := hA.hN3; omega) (by have := C.hn; omega))
      (C.hfI w)
  have hy : max 1 (w.1 C.y) ≤ exp (log Nb + C.Λ) :=
    max_le (one_le_exp (by positivity)) ((C.hyI w hw).trans (exp_le_exp.mpr (by linarith)))
  have h := abv_ev2_near w.1 P hA.hP hA.he (hA.hPI w) C.f Q hQ hdQ C.x C.y C.z hx1 C.hxyz hy hfx
  have hQn : pnorm w.1 Q ≤ exp ((t + 2) * log Nb + EP + t * C.Λ) := by
    rw [← pnorm_X_pow_mul w.1 C.n Q, ← hQ]
    refine (pnorm_eval_le w.1 P hA.hP hA.he (hA.hPI w) C.f hfdeg (one_le_exp hΛ) (C.hfI w)).trans ?_
    have e1 := cf_le_exp (v := w.1) hA.hN1 (by omega)
    have e2 := cf_le_exp (v := w.1) hA.hN2 (by omega)
    have e3 := cf_le_exp (v := w.1) (k := C.n - 1 + 1) (N := Nb) (by have := hA.hN3; omega)
      (by omega)
    have e4 := pow_le_exp (cf_nonneg w.1 _) e3 t
    have e5 := pow_le_exp (exp_pos _).le (le_refl (exp C.Λ)) t
    have := exp_mul_le (cf_nonneg _ _) e1 (exp_mul_le
      (mul_nonneg (cf_nonneg _ _) (exp_pos _).le)
      (exp_mul_le (cf_nonneg _ _) e2 (le_refl (exp EP)))
      (exp_mul_le (pow_nonneg (cf_nonneg _ _) _) e4 e5))
    refine this.trans (exp_le_exp.mpr (by nlinarith))
  have hA1 : cf w.1 (e + t * (C.n - 1) + 1) * pnorm w.1 Q ≤
      exp ((t + 3) * log Nb + EP + (t + 1) * C.Λ) := by
    refine (exp_mul_le (cf_nonneg _ _) (cf_le_exp hA.hN4 (by omega)) hQn).trans
      (exp_le_exp.mpr (by nlinarith))
  have hA2 : w.1 C.z * (cf w.1 (t + 1) * (cf w.1 (e + 1) * exp EP *
      (cf w.1 (t + 1) * exp (log Nb + C.Λ) ^ t))) ≤
      exp ((t + 3) * log Nb + EP + (t + 1) * C.Λ) := by
    have e1 := cf_le_exp (v := w.1) hA.hN1 (by omega)
    have e2 := cf_le_exp (v := w.1) hA.hN2 (by omega)
    have e5 := pow_le_exp (exp_pos _).le (le_refl (exp (log Nb + C.Λ))) t
    have := exp_mul_le (w.1.nonneg _) (C.hzI w hw) (exp_mul_le (cf_nonneg _ _) e1
      (exp_mul_le (mul_nonneg (cf_nonneg _ _) (exp_pos _).le)
        (exp_mul_le (cf_nonneg _ _) e2 (le_refl (exp EP)))
        (exp_mul_le (cf_nonneg _ _) e1 e5)))
    refine this.trans (exp_le_exp.mpr (by nlinarith))
  have hΓ : cf w.1 2 * max (cf w.1 (e + t * (C.n - 1) + 1) * pnorm w.1 Q)
      (w.1 C.z * (cf w.1 (t + 1) * (cf w.1 (e + 1) * exp EP *
        (cf w.1 (t + 1) * exp (log Nb + C.Λ) ^ t)))) ≤
      exp ((t + 4) * log Nb + EP + (t + 1) * C.Λ) := by
    have e0 := cf_le_exp (v := w.1) (k := 2) (N := Nb) hA.hN5 (by omega)
    refine (exp_mul_le (cf_nonneg _ _) e0 (max_le hA1 hA2)).trans (exp_le_exp.mpr (by nlinarith))
  have hfin := h.trans (mul_le_mul_of_nonneg_left hΓ (pow_nonneg (w.1.nonneg _) _))
  have hl := log_le_pow_mul_exp (w.1.pos hne) (w.1.pos C.x_ne_zero) hfin
  rw [C.log_abv_x] at hl
  have e : w.1 C.α = w C.α := rfl
  rw [e] at hl
  convert hl using 1
  ring

/-- The local bound where `|α| ≤ 1`, infinite place. -/
lemma vanish_low_inf {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) (w : InfinitePlace K) (hwα : w C.α ≤ 1) :
    log (w (ev2 P C.x C.y)) ≤ e * C.G * (-log (w C.α)) + (2 * log Nb + EP + t * C.Λ) := by
  have hw : w ≠ C.w0 := by
    rintro rfl; linarith [C.hα1]
  have hx1 : 1 ≤ w C.x := C.one_le_abv_x (C.abv_α_pos w.1) hwα
  have hNb : 1 ≤ Nb := le_trans (by omega) hA.hN1
  have hlogN := log_nonneg_of_one_le_nat hNb
  have h := abv_ev2_le w.1 P hA.hP hA.he (hA.hPI w) C.x C.y
  rw [max_eq_right (show 1 ≤ w.1 C.x from hx1)] at h
  have hy : max 1 (w.1 C.y) ≤ exp C.Λ := max_le (one_le_exp C.hΛ) (C.hyI w hw)
  have hrest : cf w.1 (t + 1) * (cf w.1 (e + 1) * exp EP * max 1 (w.1 C.y) ^ t) ≤
      exp (2 * log Nb + EP + t * C.Λ) := by
    have e1 := cf_le_exp (v := w.1) hA.hN1 (by omega)
    have e2 := cf_le_exp (v := w.1) hA.hN2 (by omega)
    have e5 := pow_le_exp (max_one_nonneg _) hy t
    have := exp_mul_le (cf_nonneg _ _) e1 (exp_mul_le (mul_nonneg (cf_nonneg _ _) (exp_pos _).le)
      (exp_mul_le (cf_nonneg _ _) e2 (le_refl (exp EP))) e5)
    refine this.trans (exp_le_exp.mpr (by nlinarith))
  have hfin : w.1 (ev2 P C.x C.y) ≤ w.1 C.x ^ e * exp (2 * log Nb + EP + t * C.Λ) := by
    refine h.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hrest
      (pow_nonneg (w.1.nonneg _) _)))
  have hl := log_le_pow_mul_exp (w.1.pos hne) (w.1.pos C.x_ne_zero) hfin
  rw [C.log_abv_x] at hl
  have e : w.1 C.α = w C.α := rfl
  rw [e] at hl
  convert hl using 1
  ring

lemma finitePlace_nonarch (v : FinitePlace K) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

lemma max_one_pow_exp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : max 1 a ^ k = exp (k * log⁺ a) :=
  max_one_pow_eq_exp a ha k

/-- The local bound on `𝒱` at a finite place. -/
lemma vanish_V_fin {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) (v : FinitePlace K) (hvα : 1 < v C.α) :
    log (v (ev2 P C.x C.y)) ≤ C.n * C.G * (-log (v C.α)) +
      (t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹)) := by
  obtain ⟨Q, hQ⟩ := hA.hdiv
  have hdQ := C.natDegree_Q hA.hP hA.he hQ
  have hna := finitePlace_nonarch v
  have hcf : ∀ k, cf v.1 k = 1 := fun k => cf_of_nonarch hna k
  have hx1 : v C.x ≤ 1 := C.abv_x_le_one hvα.le
  have hfdeg : C.f.natDegree ≤ C.n - 1 := by have := C.hfdeg; omega
  set A1 := max 1 (v.1 C.α) ^ C.d0 with hA1
  set F := max 1 (v.1 C.α⁻¹) ^ C.D with hF
  have hA1g : 1 ≤ A1 := one_le_pow₀ (one_le_max_one _)
  have hFg : 1 ≤ F := one_le_pow₀ (one_le_max_one _)
  set Mx := A1 * F with hMx
  have hMx1 : 1 ≤ Mx := one_le_mul_of_one_le_of_one_le hA1g hFg
  have hy : max 1 (v.1 C.y) ≤ Mx :=
    max_le hMx1 ((C.hyF v).trans (le_mul_of_one_le_right (pow_nonneg (max_one_nonneg _) _) hFg))
  have hfF : pnorm v.1 C.f ≤ F := C.hfF v
  have hfx : max 1 (v.1 (C.f.eval C.x)) ≤ Mx := by
    refine max_le hMx1 ?_
    refine (abv_eval_le v.1 C.f hfdeg C.x).trans ?_
    rw [max_eq_left (show v.1 C.x ≤ 1 from hx1), one_pow, mul_one, hcf, one_mul]
    exact hfF.trans (le_mul_of_one_le_left (by linarith) hA1g)
  have h := abv_ev2_near v.1 P hA.hP hA.he (hA.hPF v) C.f Q hQ hdQ C.x C.y C.z hx1 C.hxyz hy hfx
  simp only [hcf, one_mul] at h
  have hQn : pnorm v.1 Q ≤ Mx ^ (t + 1) := by
    rw [← pnorm_X_pow_mul v.1 C.n Q, ← hQ]
    refine (pnorm_eval_le v.1 P hA.hP hA.he (hA.hPF v) C.f hfdeg hFg hfF).trans ?_
    simp only [hcf, one_mul, one_pow]
    calc F ^ t ≤ Mx ^ t := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hA1g) t
      _ ≤ Mx ^ (t + 1) := pow_le_pow_right₀ hMx1 (by omega)
  have hz2 : v.1 C.z * Mx ^ t ≤ Mx ^ (t + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right ((C.hzF v).trans
      (le_mul_of_one_le_right (pow_nonneg (max_one_nonneg _) _) hFg)) (by positivity)
  have hΓ := max_le hQn hz2
  have hMxe : Mx ^ (t + 1) = exp ((t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹))) := by
    rw [hMx, hA1, hF, max_one_pow_exp _ (v.1.nonneg _), max_one_pow_exp _ (v.1.nonneg _),
      ← exp_add, ← exp_nat_mul]
    push_cast; ring_nf; rfl
  have hfin : v.1 (ev2 P C.x C.y) ≤ v.1 C.x ^ C.n *
      exp ((t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹))) := by
    rw [← hMxe]
    exact h.trans (mul_le_mul_of_nonneg_left hΓ (pow_nonneg (v.1.nonneg _) _))
  have hl := log_le_pow_mul_exp (v.1.pos hne) (v.1.pos C.x_ne_zero) hfin
  rw [C.log_abv_x] at hl
  have e : v.1 C.α = v C.α := rfl
  rw [e] at hl
  convert hl using 1
  ring

/-- The local bound where `|α| ≤ 1`, finite place. -/
lemma vanish_low_fin {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) (v : FinitePlace K) (hvα : v C.α ≤ 1) :
    log (v (ev2 P C.x C.y)) ≤ e * C.G * (-log (v C.α)) +
      (t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹)) := by
  have hna := finitePlace_nonarch v
  have hcf : ∀ k, cf v.1 k = 1 := fun k => cf_of_nonarch hna k
  have hx1 : 1 ≤ v C.x := C.one_le_abv_x (C.abv_α_pos v.1) hvα
  have h := abv_ev2_le v.1 P hA.hP hA.he (hA.hPF v) C.x C.y
  simp only [hcf, one_mul] at h
  rw [max_eq_right (show 1 ≤ v.1 C.x from hx1)] at h
  have hy : max 1 (v.1 C.y) ^ t ≤ exp ((t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹))) := by
    have h1 : max 1 (v.1 C.y) ≤ max 1 (v.1 C.α) ^ C.d0 :=
      max_le (one_le_pow₀ (one_le_max_one _)) (C.hyF v)
    have h2 := pow_le_pow_left₀ (max_one_nonneg _) h1 t
    rw [← pow_mul, max_one_pow_exp (v.1 C.α) (v.1.nonneg _)] at h2
    refine h2.trans (exp_le_exp.mpr ?_)
    have hp : (0 : ℝ) ≤ log⁺ (v C.α) := posLog_nonneg
    have hq : (0 : ℝ) ≤ log⁺ (v C.α⁻¹) := posLog_nonneg
    have h1 : (0 : ℝ) ≤ C.d0 * log⁺ (v C.α) := mul_nonneg (Nat.cast_nonneg _) hp
    have h2 : (0 : ℝ) ≤ C.D * log⁺ (v C.α⁻¹) := mul_nonneg (Nat.cast_nonneg _) hq
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    push_cast
    have e : v.1 C.α = v C.α := rfl
    rw [e]
    nlinarith [mul_nonneg ht h2, mul_nonneg ht h1]
  have hfin : v.1 (ev2 P C.x C.y) ≤ v.1 C.x ^ e *
      exp ((t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹))) :=
    h.trans (mul_le_mul_of_nonneg_left hy (pow_nonneg (v.1.nonneg _) _))
  have hl := log_le_pow_mul_exp (v.1.pos hne) (v.1.pos C.x_ne_zero) hfin
  rw [C.log_abv_x] at hl
  have e : v.1 C.α = v C.α := rfl
  rw [e] at hl
  convert hl using 1
  ring

end CoreData

lemma finsum_posLog_le_logM (a : K) : ∑ᶠ v : FinitePlace K, log⁺ (v a) ≤ logM a := by
  rw [logM, logHeight₁_eq_psum, psum]
  have : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w a) :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
  linarith

lemma logM_inv (a : K) : logM a⁻¹ = logM a := Height.logHeight₁_inv a

lemma logM_nonneg (a : K) : 0 ≤ logM a := Height.zero_le_logHeight₁ a

namespace CoreData

variable (C : CoreData K)

/-- The finite-place budget. -/
def Γf (t : ℕ) (v : FinitePlace K) : ℝ :=
  (t + 1) * (C.d0 * log⁺ (v C.α) + C.D * log⁺ (v C.α⁻¹))

lemma Γf_support (t : ℕ) : Function.HasFiniteSupport (C.Γf t) := by
  have h1 := posLog_support_finite C.α
  have h2 := posLog_support_finite C.α⁻¹
  have : C.Γf t = ((t : ℝ) + 1) • ((C.d0 : ℝ) • (fun v : FinitePlace K => log⁺ (v C.α)) +
      (C.D : ℝ) • (fun v : FinitePlace K => log⁺ (v C.α⁻¹))) := by
    funext v; simp [Γf, smul_eq_mul]
  rw [this]
  exact support_smul_finite _ (support_add_finite (support_smul_finite _ h1)
    (support_smul_finite _ h2))

lemma finsum_Γf_le (t : ℕ) : ∑ᶠ v, C.Γf t v ≤ (t + 1) * (C.d0 + C.D) * logM C.α := by
  have h1 := posLog_support_finite C.α
  have h2 := posLog_support_finite C.α⁻¹
  have e : (∑ᶠ v, C.Γf t v) = (t + 1) * (C.d0 * ∑ᶠ v : FinitePlace K, log⁺ (v C.α) +
      C.D * ∑ᶠ v : FinitePlace K, log⁺ (v C.α⁻¹)) := by
    simp only [Γf]
    rw [← mul_finsum, finsum_add_distrib, ← mul_finsum, ← mul_finsum]
    · exact h1.subset (fun v hv => by
        simp only [Function.mem_support] at hv ⊢; intro h; exact hv (by rw [h, mul_zero]))
    · exact h2.subset (fun v hv => by
        simp only [Function.mem_support] at hv ⊢; intro h; exact hv (by rw [h, mul_zero]))
  rw [e]
  have a1 := finsum_posLog_le_logM C.α
  have a2 := finsum_posLog_le_logM C.α⁻¹
  rw [logM_inv] at a2
  have hd0 : (0 : ℝ) ≤ C.d0 := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ C.D := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t + 1 := by positivity
  calc (t + 1 : ℝ) * (C.d0 * ∑ᶠ v : FinitePlace K, log⁺ (v C.α) +
        C.D * ∑ᶠ v : FinitePlace K, log⁺ (v C.α⁻¹))
      ≤ (t + 1) * (C.d0 * logM C.α + C.D * logM C.α) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Equation (6).**  If `P(x,y) ≠ 0` then the stated inequality holds. -/
theorem vanish {P : BiPoly K} {t e : ℕ} {EP : ℝ} {Nb : ℕ} (hA : AuxBound C P t e EP Nb)
    (hne : ev2 P C.x C.y ≠ 0) :
    0 ≤ -(C.n * C.G : ℝ) * (logM C.α - log (C.w0 C.α)) + e * C.G * logM C.α +
      (Module.finrank ℚ K * ((t + 6) * (log Nb + C.Λ) + EP) + t * C.J * log (C.w0 C.α) +
        (t + 1) * (C.d0 + C.D) * logM C.α) := by
  have hNb : 1 ≤ Nb := le_trans (by omega) hA.hN1
  have hlogN := log_nonneg_of_one_le_nat hNb
  have hΛ := C.hΛ
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set c := ((t : ℝ) + 6) * (log Nb + C.Λ) + EP with hc
  let Γi : InfinitePlace K → ℝ := fun w => c + (if w = C.w0 then t * C.J * log (C.w0 C.α) else 0)
  have hL := liouville_x C.α_ne_zero C.hmult C.hα1 hne 0 C.n e C.G Γi (C.Γf t) (C.Γf_support t)
    ?_ ?_ ?_ ?_ ?_
  · have hpsum : psum Γi (C.Γf t) ≤ Module.finrank ℚ K * c + t * C.J * log (C.w0 C.α) +
        (t + 1) * (C.d0 + C.D) * logM C.α := by
      unfold psum
      have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) * Γi w =
          Module.finrank ℚ K * c + t * C.J * log (C.w0 C.α) := by
        simp only [Γi, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true, C.hmult, Nat.cast_one, one_mul]
        have hm : (∑ w : InfinitePlace K, (w.mult : ℝ)) = Module.finrank ℚ K := by
          exact_mod_cast InfinitePlace.sum_mult_eq
        rw [← Finset.sum_mul, hm]
      rw [hs]
      have := C.finsum_Γf_le t
      linarith
    nlinarith [hpsum]
  · -- real place
    have := C.vanish_w0 hA hne
    simp only [Γi, ite_true]
    have : (2 : ℝ) * log Nb + t * C.Λ ≤ (t + 6) * (log Nb + C.Λ) := by nlinarith
    linarith
  · intro w hw hwα
    have := C.vanish_V_inf hA hne w hw hwα
    simp only [Γi, hw, ite_false, add_zero]
    have : ((t : ℝ) + 4) * log Nb + (t + 1) * C.Λ ≤ (t + 6) * (log Nb + C.Λ) := by nlinarith
    linarith
  · intro w hwα
    have hw : w ≠ C.w0 := by rintro rfl; linarith [C.hα1]
    have := C.vanish_low_inf hA hne w hwα
    simp only [Γi, hw, ite_false, add_zero]
    have : (2 : ℝ) * log Nb + t * C.Λ ≤ (t + 6) * (log Nb + C.Λ) := by nlinarith
    linarith
  · intro v hvα
    have := C.vanish_V_fin hA hne v hvα
    simp only [Γf]
    linarith
  · intro v hvα
    have := C.vanish_low_fin hA hne v hvα
    simp only [Γf]
    linarith

end CoreData

end Astra.Fourier
