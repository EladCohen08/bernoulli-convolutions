import Astra.FactorGoal

/-!
# Second bullet of Section 4 with a general cofactor

`CoreData.X_pow_dvd_of_elt` is `CoreData.X_pow_dvd` with the cofactor `a(x)` replaced by an
arbitrary element `q` of `K`, of which we only need local bounds at the expanding places
`𝒱 = {v ≠ w0 : |α|_v > 1}`.  In the lifting step `q` is the divided difference
`(R(x, f(x)) - R(x, y)) / (f(x) - y)`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

namespace CoreData

variable (C : CoreData K)

/-- **Second bullet of Section 4**, general cofactor. -/
lemma X_pow_dvd_of_elt {T : K[X]} {q : K} {ΛT : ℝ} {M : ℕ} (hT : HtLe T ΛT)
    (hTd : T.natDegree ≤ M) (hTx : T.eval C.x = q * (C.x ^ C.n * C.z))
    (bqi : InfinitePlace K → ℝ) (bqf : FinitePlace K → ℝ) (hqi0 : ∀ w, 0 ≤ bqi w)
    (hqf0 : ∀ v, 0 ≤ bqf v) (hqs : Function.HasFiniteSupport bqf)
    (hqI : ∀ w : InfinitePlace K, w ≠ C.w0 → 1 < w C.α → w q ≤ exp (bqi w))
    (hqF : ∀ v : FinitePlace K, 1 < v C.α → v q ≤ exp (bqf v))
    (hbig : ΛT + psum bqi bqf + Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) +
      C.d0 * logM C.α < C.G * (logM C.α - log (C.w0 C.α))) :
    X ^ C.n ∣ T := by
  classical
  by_contra hnd
  rw [X_pow_dvd_iff] at hnd
  push Not at hnd
  have hex : ∃ d, d < C.n ∧ T.coeff d ≠ 0 := hnd
  set i := Nat.find hex with hi_def
  have hi : i < C.n ∧ T.coeff i ≠ 0 := Nat.find_spec hex
  have hlow : ∀ k < i, T.coeff k = 0 := fun k hk => by
    by_contra h; exact Nat.find_min hex hk ⟨by have := hi.1; omega, h⟩
  obtain ⟨T', hT'⟩ : X ^ i ∣ T := (X_pow_dvd_iff).mpr hlow
  have hc : ∀ k, T'.coeff k = T.coeff (k + i) := by
    intro k; rw [hT', coeff_X_pow_mul]
  set r := T.coeff i with hr_def
  have hr0 : T'.coeff 0 = r := by rw [hc, zero_add]
  set T'' := T'.divX
  have hc'' : ∀ k, T''.coeff k = T.coeff (k + 1 + i) := by
    intro k; rw [coeff_divX, hc]
  have hsplit : T' = X * T'' + Polynomial.C r := by rw [← hr0]; exact (X_mul_divX_add T').symm
  have hx0 := C.x_ne_zero
  have hTx' : T.eval C.x = C.x ^ i * (C.x * T''.eval C.x + r) := by
    rw [hT', eval_mul, eval_pow, eval_X, hsplit]; simp
  set E := q * C.x ^ (C.n - i - 1) * C.z - T''.eval C.x with hE_def
  have hrE : r = C.x * E := by
    have hn : C.x ^ C.n = C.x ^ i * (C.x * C.x ^ (C.n - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; have := hi.1; omega
    have h1 := hTx'.symm.trans hTx
    rw [hn] at h1
    have h2 : C.x * T''.eval C.x + r = q * (C.x * C.x ^ (C.n - i - 1) * C.z) := by
      have hxi : C.x ^ i ≠ 0 := pow_ne_zero _ hx0
      apply mul_left_cancel₀ hxi; rw [h1]; ring
    rw [hE_def]; linear_combination h2
  have hr : r ≠ 0 := hi.2
  have hT''d : T''.natDegree ≤ M := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [hc'']
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hpT'' : ∀ v : AbsoluteValue K ℝ, pnorm v T'' ≤ pnorm v T := fun v =>
    pnorm_le v (pnorm_nonneg _ _) (fun k => by rw [hc'']; exact le_pnorm v T _)
  -- local bound for `E` where `|x| ≤ 1`
  have hEloc : ∀ (v : AbsoluteValue K ℝ) (ba bT Z : ℝ), 0 ≤ ba → 0 ≤ bT → 0 ≤ Z →
      v C.x ≤ 1 → v q ≤ exp ba → pnorm v T ≤ exp bT → v C.z ≤ exp Z →
      v E ≤ cf v 2 * cf v (M + 1) * exp (ba + bT + Z) := by
    intro v ba bT Z hba hbT hZ hx hpa hpT hz
    have hcf := cf_nonneg v (M + 1)
    have hcf1 : 1 ≤ cf v (M + 1) := one_le_cf v (by omega)
    have h1 : v (q * C.x ^ (C.n - i - 1) * C.z) ≤ cf v (M + 1) * exp (ba + bT + Z) := by
      rw [map_mul, map_mul, map_pow]
      have e2 : v C.x ^ (C.n - i - 1) ≤ 1 := pow_le_one₀ (v.nonneg _) hx
      calc v q * v C.x ^ (C.n - i - 1) * v C.z
          ≤ exp ba * 1 * exp Z := by gcongr
        _ = 1 * exp (ba + Z) := by rw [exp_add]; ring
        _ ≤ cf v (M + 1) * exp (ba + bT + Z) :=
            mul_le_mul hcf1 (exp_le_exp.mpr (by linarith)) (exp_pos _).le hcf
    have h2 : v (T''.eval C.x) ≤ cf v (M + 1) * exp (ba + bT + Z) := by
      refine (abv_eval_le_of_le_one C v hT''d hx).trans ?_
      refine mul_le_mul_of_nonneg_left ((hpT'' v).trans (hpT.trans ?_)) hcf
      exact exp_le_exp.mpr (by linarith)
    calc v E ≤ cf v 2 * max (v (q * C.x ^ (C.n - i - 1) * C.z)) (v (T''.eval C.x)) :=
          abv_sub_le_cf2 v _ _
      _ ≤ cf v 2 * (cf v (M + 1) * exp (ba + bT + Z)) :=
          mul_le_mul_of_nonneg_left (max_le h1 h2) (cf_nonneg v 2)
      _ = _ := by ring
  have hrT : ∀ v : AbsoluteValue K ℝ, v r ≤ pnorm v T := fun v => le_pnorm v T i
  obtain ⟨biT, bfT, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hT
  have hlog2M : 0 ≤ log (2 * ((M : ℝ) + 1)) := log_nonneg (by
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith)
  have hΛ := C.hΛ
  set Γi : InfinitePlace K → ℝ := fun w => bqi w + biT w + (log (2 * (M + 1)) + C.Λ)
  set Γf : FinitePlace K → ℝ := fun v => bqf v + (bfT v + C.d0 * log⁺ (v C.α))
  have hsf : Function.HasFiniteSupport Γf :=
    support_add_finite hqs (support_add_finite hT3 (posLog_α_support C.α C.d0))
  have hL := liouville_x C.α_ne_zero C.hmult C.hα1 hr 0 1 0 C.G Γi Γf hsf ?_ ?_ ?_ ?_ ?_
  · have hps : psum Γi Γf ≤ psum bqi bqf + ΛT +
        Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) + C.d0 * logM C.α := by
      have e1 : psum Γi Γf = psum bqi bqf + psum biT (fun v => bfT v + C.d0 * log⁺ (v C.α)) +
          Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) :=
        psum_add_const _ _ _ _ _ hqs (support_add_finite hT3 (posLog_α_support C.α C.d0))
      rw [e1, psum_add_fin _ _ _ hT3 (posLog_α_support C.α C.d0)]
      have := finsum_d_posLog_le C.α C.d0
      linarith
    linarith
  · -- the real place: trivial bound
    have h := (hrT C.w0.1).trans (hT4 C.w0)
    have := Real.log_le_log (C.w0.1.pos hr) h
    rw [log_exp] at this
    simp only [Γi]
    have := hqi0 C.w0
    change log (C.w0.1 r) ≤ _
    linarith
  · intro w hw hwα
    have hx : w C.x ≤ 1 := C.abv_x_le_one hwα.le
    have hz : w C.z ≤ exp C.Λ := C.hzI w hw
    have h := hEloc w.1 (bqi w) (biT w) C.Λ (hqi0 w) (hT1 w) hΛ hx (hqI w hw hwα) (hT4 w) hz
    have hE0 : 0 < w.1 E := w.1.pos (by rintro h; rw [h, mul_zero] at hrE; exact hr hrE)
    have hcf2 : cf w.1 2 * cf w.1 (M + 1) ≤ 2 * (M + 1) := by
      have a1 := cf_le_succ w.1 1; have a2 := cf_le_succ w.1 M
      norm_num at a1
      exact mul_le_mul a1 a2 (cf_nonneg _ _) (by norm_num)
    have hl : log (w E) ≤ log (2 * (M + 1)) + (bqi w + biT w + C.Λ) := by
      have := Real.log_le_log hE0 (h.trans (mul_le_mul_of_nonneg_right hcf2 (exp_pos _).le))
      rwa [log_mul (by positivity) (exp_pos _).ne', log_exp] at this
    have hlx := C.log_abv_x w.1
    rw [hrE]
    change log (w.1 (C.x * E)) ≤ _
    rw [map_mul, log_mul (w.1.pos hx0).ne' hE0.ne', hlx]
    simp only [Γi]
    change log (w.1 E) ≤ _ at hl
    change _ ≤ 1 * (C.G : ℝ) * -log (w.1 C.α) + _
    linarith
  · intro w hwα
    have h := (hrT w.1).trans (hT4 w)
    have := Real.log_le_log (w.1.pos hr) h
    rw [log_exp] at this
    simp only [Γi]
    have := hqi0 w
    change log (w.1 r) ≤ _
    linarith
  · intro v hvα
    have hx : v C.x ≤ 1 := C.abv_x_le_one hvα.le
    have hz : v C.z ≤ exp (C.d0 * log⁺ (v C.α)) := by
      have := C.hzF v
      rwa [max_one_pow_exp _ (by exact v.1.nonneg C.α : (0:ℝ) ≤ v C.α)] at this
    have h := hEloc v.1 (bqf v) (bfT v) (C.d0 * log⁺ (v C.α)) (hqf0 v) (hT2 v)
      (mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) hx (hqF v hvα) (hT5 v) hz
    rw [cf_of_nonarch (finitePlace_nonarch v), cf_of_nonarch (finitePlace_nonarch v),
      one_mul, one_mul] at h
    have hE0 : 0 < v.1 E := v.1.pos (by rintro h; rw [h, mul_zero] at hrE; exact hr hrE)
    have hl := Real.log_le_log hE0 h
    rw [log_exp] at hl
    have hlx := C.log_abv_x v.1
    rw [hrE]
    change log (v.1 (C.x * E)) ≤ _
    rw [map_mul, log_mul (v.1.pos hx0).ne' hE0.ne', hlx]
    simp only [Γf]
    change log (v.1 E) ≤ _ at hl
    change _ ≤ 1 * (C.G : ℝ) * -log (v.1 C.α) + _
    linarith
  · intro v hvα
    have h := (hrT v.1).trans (hT5 v)
    have := Real.log_le_log (v.1.pos hr) h
    rw [log_exp] at this
    simp only [Γf]
    have := hqf0 v
    have : 0 ≤ (C.d0 : ℝ) * log⁺ (v C.α) := mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
    change log (v.1 r) ≤ _
    linarith

end CoreData

end Astra.Fourier
