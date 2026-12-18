import Astra.Fourier.Setup
import Astra.Fourier.Eval

/-!
# The window data and the vanishing estimate (6)

`CoreData` packages one window of Section 3: `x = α^{-G}`, the polynomial `f` of degree `< n`,
the numbers `y = -Z_J` and `z = Z_{J+nG}` with the central identity (3)
`f(x) - y = x^n z`, and the local size bounds of Section 2 (all infinite places other than
`w0`: `≤ e^Λ`; `w0`: `|y| ≤ e^Λ α^J`; finite places: powers of `max(1,|α^{±1}|_v)`).

`vanish` is equation (6): if `P(x,y) ≠ 0` for a polynomial with `deg_Y P ≤ t`,
`deg_X P ≤ e`, `X^n ∣ P(X, f(X))`, integral coefficients of size `≤ e^{E_P}`, then
`0 ≤ -nG(log M - log α) + eG log M + Err`, with an explicit `Err`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

/-- One window of the argument. -/
structure CoreData (K : Type*) [Field K] [NumberField K] where
  α : K
  w0 : InfinitePlace K
  hmult : w0.mult = 1
  hα1 : 1 < w0 α
  n : ℕ
  G : ℕ
  J : ℕ
  D : ℕ
  d0 : ℕ
  f : K[X]
  y : K
  z : K
  Λ : ℝ
  hΛ : 0 ≤ Λ
  hn : 1 ≤ n
  hfdeg : f.natDegree < n
  hfI : ∀ w : InfinitePlace K, pnorm w.1 f ≤ exp Λ
  hfF : ∀ v : FinitePlace K, pnorm v.1 f ≤ max 1 (v α⁻¹) ^ D
  hyI : ∀ w : InfinitePlace K, w ≠ w0 → w y ≤ exp Λ
  hy0 : w0 y ≤ exp Λ * w0 α ^ J
  hyF : ∀ v : FinitePlace K, v y ≤ max 1 (v α) ^ d0
  hzI : ∀ w : InfinitePlace K, w ≠ w0 → w z ≤ exp Λ
  hzF : ∀ v : FinitePlace K, v z ≤ max 1 (v α) ^ d0
  hxyz : f.eval (α⁻¹ ^ G) - y = (α⁻¹ ^ G) ^ n * z

namespace CoreData

variable (C : CoreData K)

/-- `x = α^{-G}`. -/
def x : K := C.α⁻¹ ^ C.G

lemma α_ne_zero : C.α ≠ 0 := by
  intro h; have := C.hα1; rw [h, map_zero] at this; linarith

lemma x_ne_zero : C.x ≠ 0 := pow_ne_zero _ (inv_ne_zero C.α_ne_zero)

lemma abv_x (v : AbsoluteValue K ℝ) : v C.x = (v C.α)⁻¹ ^ C.G := by
  rw [x, map_pow, map_inv₀]

lemma abv_x_le_one {v : AbsoluteValue K ℝ} (h : 1 ≤ v C.α) : v C.x ≤ 1 := by
  rw [abv_x]; exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ h)

lemma one_le_abv_x {v : AbsoluteValue K ℝ} (h0 : 0 < v C.α) (h : v C.α ≤ 1) : 1 ≤ v C.x := by
  rw [abv_x]; exact one_le_pow₀ (one_le_inv₀ h0 |>.mpr h)

lemma log_abv_x (v : AbsoluteValue K ℝ) :
    log (v C.x) = C.G * (-log (v C.α)) := by
  rw [abv_x, log_pow, log_inv]

lemma abv_α_pos (v : AbsoluteValue K ℝ) : 0 < v C.α := v.pos C.α_ne_zero

end CoreData

/-! ### Norm of `P(X, f(X))` -/

lemma pnorm_eval_le (v : AbsoluteValue K ℝ) (P : BiPoly K) {t e m : ℕ} (hP : P.natDegree ≤ t)
    (he : ∀ j, (P.coeff j).natDegree ≤ e) {bP : ℝ} (hb : ∀ j, pnorm v (P.coeff j) ≤ bP)
    (f : K[X]) (hf : f.natDegree ≤ m) {F : ℝ} (hF1 : 1 ≤ F) (hF : pnorm v f ≤ F) :
    pnorm v (P.eval f) ≤ cf v (t + 1) * (cf v (e + 1) * bP * (cf v (m + 1) ^ t * F ^ t)) := by
  have hbP : 0 ≤ bP := le_trans (pnorm_nonneg v _) (hb 0)
  have hcm : 1 ≤ cf v (m + 1) := one_le_cf v (by omega)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  have hB : 0 ≤ cf v (e + 1) * bP * (cf v (m + 1) ^ t * F ^ t) := by
    have := cf_nonneg v (e + 1); positivity
  refine (pnorm_sum_le v _ _ hB (fun j hj => ?_)).trans (by simp)
  have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (pnorm_mul_le v _ _ (he j)).trans ?_
  have hpow := pnorm_pow_le v f hf j
  have hce := cf_nonneg v (e + 1)
  have hfj : pnorm v (f ^ j) ≤ cf v (m + 1) ^ t * F ^ t := by
    refine hpow.trans (mul_le_mul ?_ ?_ (pow_nonneg (pnorm_nonneg v f) _) (by positivity))
    · exact pow_le_pow_right₀ hcm hj
    · exact (pow_le_pow_left₀ (pnorm_nonneg v f) hF j).trans (pow_le_pow_right₀ hF1 hj)
  calc cf v (e + 1) * (pnorm v (P.coeff j) * pnorm v (f ^ j))
      ≤ cf v (e + 1) * (bP * (cf v (m + 1) ^ t * F ^ t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hb j) hfj (pnorm_nonneg v _) hbP) hce
    _ = _ := by ring

lemma natDegree_eval_le (P : BiPoly K) {t e m : ℕ} (hP : P.natDegree ≤ t)
    (he : ∀ j, (P.coeff j).natDegree ≤ e) (f : K[X]) (hf : f.natDegree ≤ m) :
    (P.eval f).natDegree ≤ e + t * m := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine natDegree_mul_le.trans ?_
  have := natDegree_pow_le (p := f) (n := j)
  have : j * f.natDegree ≤ t * m := Nat.mul_le_mul hj hf
  have := he j
  omega

lemma log_le_pow_mul_exp {a u Γ : ℝ} {k : ℕ} (ha : 0 < a) (hu : 0 < u)
    (h : a ≤ u ^ k * exp Γ) : log a ≤ k * log u + Γ := by
  have := Real.log_le_log ha h
  rwa [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at this

lemma cf_le_exp_log (v : AbsoluteValue K ℝ) {k N : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    cf v k ≤ exp (log N) := by
  rw [exp_log (by exact_mod_cast hN)]
  refine (cf_le v k).trans ?_
  exact_mod_cast max_le hN hk

lemma max_one_pow_eq_exp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    max 1 a ^ k = exp (k * log⁺ a) := by
  rw [posLog_eq_log_max_one ha, ← log_pow, exp_log (pow_pos (by positivity) _)]

/-- Hypotheses on an auxiliary polynomial. -/
structure AuxBound (C : CoreData K) (P : BiPoly K) (t e : ℕ) (EP : ℝ) (Nb : ℕ) : Prop where
  hP : P.natDegree ≤ t
  he : ∀ j, (P.coeff j).natDegree ≤ e
  hdiv : X ^ C.n ∣ P.eval C.f
  hEP : 0 ≤ EP
  hPI : ∀ (w : InfinitePlace K) j, pnorm w.1 (P.coeff j) ≤ exp EP
  hPF : ∀ (v : FinitePlace K) j, pnorm v.1 (P.coeff j) ≤ 1
  hN1 : t + 1 ≤ Nb
  hN2 : e + 1 ≤ Nb
  hN3 : C.n ≤ Nb
  hN4 : e + t * (C.n - 1) + 1 ≤ Nb
  hN5 : 2 ≤ Nb

end Astra.Fourier
