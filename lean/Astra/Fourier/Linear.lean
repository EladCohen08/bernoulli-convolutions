import Astra.Fourier.Gelfond

/-!
# The two bullets of Section 4 and the case `k = 1` of Section 6

For `C : CoreData K` (so `x = α^{-G}` and `f(x) - y = x^n z`):

* `CoreData.eval_ne_zero` (first bullet): a nonzero polynomial of height `≤ Λ` and degree
  `≤ N` does not vanish at `x` once `2Λ + [K:ℚ] N < G log M`.
* `CoreData.X_pow_dvd` (second bullet): if `T(x) = a(x) x^n z` then `X^n ∣ T`, once
  `G (log M - log |α|_0)` exceeds the heights involved (`M > α` makes this possible).
* `CoreData.linear_final` (Section 6, `k = 1`): if `T = a·f + b` vanishes to order `n` and
  `a(x)(f(x) - y) = T(x)` with `|f(x) - y|_0 ≥ 1`, then `a(x) = 0` once
  `G (n log |α|_0 - deg a · log M)` exceeds the heights involved.
* `exists_monic_factor`: `A₁ = g a₁`, `A₀ = g a₀` with `a₁` monic, `a₀, a₁` coprime.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma log_succ_le (m : ℝ) (hm : 0 ≤ m) : log (m + 1) ≤ m := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < m + 1); linarith

/-- A coprime splitting with monic first part. -/
lemma exists_monic_factor (A1 A0 : K[X]) (hA1 : A1 ≠ 0) :
    ∃ g a1 a0 : K[X], A1 = g * a1 ∧ A0 = g * a0 ∧ IsCoprime a1 a0 ∧ a1.Monic := by
  classical
  set g0 := GCDMonoid.gcd A1 A0
  have hg0 : g0 ≠ 0 := fun h => hA1 ((gcd_eq_zero_iff _ _).mp h).1
  set q1 := A1 / g0
  set q0 := A0 / g0
  have e1 : A1 = g0 * q1 := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left _ _)).symm
  have e0 : A0 = g0 * q0 := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right _ _)).symm
  have hcop : IsCoprime q1 q0 := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  have hq1 : q1 ≠ 0 := by intro h; rw [h, mul_zero] at e1; exact hA1 e1
  set u := q1.leadingCoeff
  have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hq1
  refine ⟨Polynomial.C u * g0, Polynomial.C u⁻¹ * q1, Polynomial.C u⁻¹ * q0, ?_, ?_, ?_, ?_⟩
  · rw [mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]; exact e1
  · rw [mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]; exact e0
  · exact (isCoprime_mul_unit_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hu)))
      q1 q0).mpr hcop
  · exact monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [inv_mul_cancel₀ hu])

lemma psum_add_fin (bi : InfinitePlace K → ℝ) (bf g : FinitePlace K → ℝ)
    (hs : Function.HasFiniteSupport bf) (hg : Function.HasFiniteSupport g) :
    psum bi (fun v => bf v + g v) = psum bi bf + ∑ᶠ v, g v := by
  unfold psum; rw [finsum_add_distrib hs hg]; ring

lemma posLog_α_support (a : K) (d : ℕ) :
    Function.HasFiniteSupport (fun v : FinitePlace K => (d : ℝ) * log⁺ (v a)) :=
  (posLog_support_finite a).subset (fun v hv => by
    simp only [Function.mem_support] at hv ⊢; intro h; exact hv (by rw [h, mul_zero]))

lemma finsum_d_posLog_le (a : K) (d : ℕ) :
    ∑ᶠ v : FinitePlace K, (d : ℝ) * log⁺ (v a) ≤ d * logM a := by
  rw [← mul_finsum]
  exact mul_le_mul_of_nonneg_left (finsum_posLog_le_logM a) (Nat.cast_nonneg d)

lemma log_le_of_le_pow_mul {a X c b : ℝ} {k : ℕ} (ha : 0 < a) (hX : 0 < X)
    (h : a ≤ X ^ k * (c * exp b)) (hc : 0 < c) : log a ≤ k * log X + log c + b := by
  have := Real.log_le_log ha h
  rwa [log_mul (by positivity) (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp,
    log_pow, ← add_assoc] at this

namespace CoreData

variable (C : CoreData K)

lemma logHeight_x : Height.logHeight₁ C.x = C.G * logM C.α := by
  rw [x, Height.logHeight₁_pow, Height.logHeight₁_inv, logM]

/-- **First bullet of Section 4.** -/
lemma eval_ne_zero {p : K[X]} {Λ : ℝ} (h : HtLe p Λ) (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) (hbig : 2 * Λ + Module.finrank ℚ K * N < C.G * logM C.α) :
    p.eval C.x ≠ 0 := by
  intro h0
  have h1 := h.logHeight_root_le hp h0
  rw [logHeight_x] at h1
  have h2 : log (p.natDegree : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos p.natDegree with h' | h'
    · rw [h']; simp
    · refine (Real.log_le_sub_one_of_pos (by exact_mod_cast h')).trans ?_
      have : (p.natDegree : ℝ) ≤ N := by exact_mod_cast hN
      linarith
  have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
  linarith

lemma pnorm_divX_le (v : AbsoluteValue K ℝ) (p : K[X]) : pnorm v p.divX ≤ pnorm v p :=
  pnorm_le v (pnorm_nonneg _ _) (fun k => by rw [coeff_divX]; exact le_pnorm v p _)

/-- Local bound at a place where `|x| ≤ 1`. -/
lemma abv_eval_le_of_le_one (v : AbsoluteValue K ℝ) {p : K[X]} {M : ℕ} (hp : p.natDegree ≤ M)
    (hx : v C.x ≤ 1) : v (p.eval C.x) ≤ cf v (M + 1) * pnorm v p := by
  have := abv_eval_le v p hp C.x
  rwa [max_eq_left hx, one_pow, mul_one] at this

lemma cf_le_succ (v : AbsoluteValue K ℝ) (M : ℕ) : cf v (M + 1) ≤ M + 1 := by
  have := cf_le v (M + 1)
  rw [max_eq_right (by exact_mod_cast Nat.le_add_left 1 M)] at this; exact_mod_cast this

/-- **Second bullet of Section 4.** -/
lemma X_pow_dvd {T a : K[X]} {ΛT Λa : ℝ} {M : ℕ} (hT : HtLe T ΛT) (ha : HtLe a Λa)
    (hTd : T.natDegree ≤ M) (had : a.natDegree ≤ M)
    (hTx : T.eval C.x = a.eval C.x * (C.x ^ C.n * C.z))
    (hbig : ΛT + Λa + Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) + C.d0 * logM C.α <
      C.G * (logM C.α - log (C.w0 C.α))) :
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
  set E := a.eval C.x * C.x ^ (C.n - i - 1) * C.z - T''.eval C.x with hE_def
  have hrE : r = C.x * E := by
    have hn : C.x ^ C.n = C.x ^ i * (C.x * C.x ^ (C.n - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; have := hi.1; omega
    have h1 := hTx'.symm.trans hTx
    rw [hn] at h1
    have h2 : C.x * T''.eval C.x + r = a.eval C.x * (C.x * C.x ^ (C.n - i - 1) * C.z) := by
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
      v C.x ≤ 1 → pnorm v a ≤ exp ba → pnorm v T ≤ exp bT → v C.z ≤ exp Z →
      v E ≤ cf v 2 * cf v (M + 1) * exp (ba + bT + Z) := by
    intro v ba bT Z hba hbT hZ hx hpa hpT hz
    have hcf := cf_nonneg v (M + 1)
    have h1 : v (a.eval C.x * C.x ^ (C.n - i - 1) * C.z) ≤ cf v (M + 1) * exp (ba + bT + Z) := by
      rw [map_mul, map_mul, map_pow]
      have e1 := abv_eval_le_of_le_one C v had hx
      have e2 : v C.x ^ (C.n - i - 1) ≤ 1 := pow_le_one₀ (v.nonneg _) hx
      have e3 : exp ba ≤ exp (ba + bT + Z) := exp_le_exp.mpr (by linarith)
      calc v (a.eval C.x) * v C.x ^ (C.n - i - 1) * v C.z
          ≤ (cf v (M + 1) * exp ba) * 1 * exp Z := by
            gcongr
            exact e1.trans (mul_le_mul_of_nonneg_left hpa hcf)
        _ = cf v (M + 1) * exp (ba + Z) := by rw [exp_add]; ring
        _ ≤ cf v (M + 1) * exp (ba + bT + Z) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hcf
    have h2 : v (T''.eval C.x) ≤ cf v (M + 1) * exp (ba + bT + Z) := by
      refine (abv_eval_le_of_le_one C v hT''d hx).trans ?_
      refine mul_le_mul_of_nonneg_left ((hpT'' v).trans (hpT.trans ?_)) hcf
      exact exp_le_exp.mpr (by linarith)
    calc v E ≤ cf v 2 * max (v (a.eval C.x * C.x ^ (C.n - i - 1) * C.z)) (v (T''.eval C.x)) :=
          abv_sub_le_cf2 v _ _
      _ ≤ cf v 2 * (cf v (M + 1) * exp (ba + bT + Z)) :=
          mul_le_mul_of_nonneg_left (max_le h1 h2) (cf_nonneg v 2)
      _ = _ := by ring
  have hrT : ∀ v : AbsoluteValue K ℝ, v r ≤ pnorm v T := fun v => le_pnorm v T i
  obtain ⟨biT, bfT, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hT
  obtain ⟨bia, bfa, ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  have hlog2M : 0 ≤ log (2 * ((M : ℝ) + 1)) := log_nonneg (by
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith)
  have hΛ := C.hΛ
  set Γi : InfinitePlace K → ℝ := fun w => bia w + biT w + (log (2 * (M + 1)) + C.Λ)
  set Γf : FinitePlace K → ℝ := fun v => bfa v + (bfT v + C.d0 * log⁺ (v C.α))
  have hsf : Function.HasFiniteSupport Γf :=
    support_add_finite ha3 (support_add_finite hT3 (posLog_α_support C.α C.d0))
  have hL := liouville_x C.α_ne_zero C.hmult C.hα1 hr 0 1 0 C.G Γi Γf hsf ?_ ?_ ?_ ?_ ?_
  · have hps : psum Γi Γf ≤ Λa + ΛT + Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) +
        C.d0 * logM C.α := by
      have e1 : psum Γi Γf = psum bia bfa + psum biT (fun v => bfT v + C.d0 * log⁺ (v C.α)) +
          Module.finrank ℚ K * (log (2 * (M + 1)) + C.Λ) :=
        psum_add_const _ _ _ _ _ ha3 (support_add_finite hT3 (posLog_α_support C.α C.d0))
      rw [e1, psum_add_fin _ _ _ hT3 (posLog_α_support C.α C.d0)]
      have := finsum_d_posLog_le C.α C.d0
      linarith
    linarith
  · -- the real place: trivial bound
    have h := (hrT C.w0.1).trans (hT4 C.w0)
    have := Real.log_le_log (C.w0.1.pos hr) h
    rw [log_exp] at this
    simp only [Γi]
    have := ha1 C.w0
    change log (C.w0.1 r) ≤ _
    linarith
  · intro w hw hwα
    have hx : w C.x ≤ 1 := C.abv_x_le_one hwα.le
    have hz : w C.z ≤ exp C.Λ := C.hzI w hw
    have h := hEloc w.1 (bia w) (biT w) C.Λ (ha1 w) (hT1 w) hΛ hx (ha4 w) (hT4 w) hz
    have hE0 : 0 < w.1 E := w.1.pos (by rintro h; rw [h, mul_zero] at hrE; exact hr hrE)
    have hcf2 : cf w.1 2 * cf w.1 (M + 1) ≤ 2 * (M + 1) := by
      have a1 := cf_le_succ w.1 1; have a2 := cf_le_succ w.1 M
      norm_num at a1
      exact mul_le_mul a1 a2 (cf_nonneg _ _) (by norm_num)
    have hl : log (w E) ≤ log (2 * (M + 1)) + (bia w + biT w + C.Λ) := by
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
    have := ha1 w
    change log (w.1 r) ≤ _
    linarith
  · intro v hvα
    have hx : v C.x ≤ 1 := C.abv_x_le_one hvα.le
    have hz : v C.z ≤ exp (C.d0 * log⁺ (v C.α)) := by
      have := C.hzF v
      rwa [max_one_pow_exp _ (by exact v.1.nonneg C.α : (0:ℝ) ≤ v C.α)] at this
    have h := hEloc v.1 (bfa v) (bfT v) (C.d0 * log⁺ (v C.α)) (ha2 v) (hT2 v)
      (mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) hx (ha5 v) (hT5 v) hz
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
    have := ha2 v
    have : 0 ≤ (C.d0 : ℝ) * log⁺ (v C.α) := mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
    change log (v.1 r) ≤ _
    linarith

/-- **Section 6, `k = 1`.** -/
lemma linear_final {a T : K[X]} {Λa ΛT : ℝ} {M D1 : ℕ} (ha : HtLe a Λa) (had : a.natDegree ≤ D1)
    (hT : HtLe T ΛT) (hTd : T.natDegree ≤ M) (hdiv : X ^ C.n ∣ T)
    (hTx : T.eval C.x = a.eval C.x * (C.f.eval C.x - C.y))
    (hgap : 1 ≤ C.w0 (C.f.eval C.x - C.y)) (hax : a.eval C.x ≠ 0)
    (hbig : Λa + ΛT + Module.finrank ℚ K * (log (M + 1) + log (D1 + 1)) <
      C.G * (C.n * log (C.w0 C.α) - D1 * logM C.α)) : False := by
  obtain ⟨W, hW⟩ := hdiv
  have hWd : W.natDegree ≤ M := by
    by_cases hW0 : W = 0
    · simp [hW0]
    · have := hTd; rw [hW, natDegree_mul (pow_ne_zero _ X_ne_zero) hW0, natDegree_X_pow] at this
      omega
  have hpW : ∀ v : AbsoluteValue K ℝ, pnorm v W = pnorm v T := fun v => by
    rw [hW, pnorm_X_pow_mul]
  obtain ⟨biT, bfT, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hT
  obtain ⟨bia, bfa, ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  set s := a.eval C.x
  have hlM : 0 ≤ log ((M : ℝ) + 1) := log_nonneg (by have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith)
  have hlD : 0 ≤ log ((D1 : ℝ) + 1) :=
    log_nonneg (by have : (0:ℝ) ≤ D1 := Nat.cast_nonneg D1; linarith)
  set Γi : InfinitePlace K → ℝ := fun w => bia w + biT w + (log (M + 1) + log (D1 + 1))
  have hL := liouville_x C.α_ne_zero C.hmult C.hα1 hax C.n 0 D1 C.G Γi bfa ha3 ?_ ?_ ?_ ?_ ?_
  · have hps : psum Γi bfa ≤ Λa + ΛT + Module.finrank ℚ K * (log (M + 1) + log (D1 + 1)) := by
      have e1 : psum Γi bfa = psum bia bfa + psum biT (fun _ => 0) +
          Module.finrank ℚ K * (log (M + 1) + log (D1 + 1)) := by
        have := psum_add_const bia biT bfa (fun _ => 0) (log (M + 1) + log (D1 + 1)) ha3
          (by show (Function.support fun _ : FinitePlace K => (0:ℝ)).Finite; simp)
        simpa using this
      have e2 : psum biT (fun _ : FinitePlace K => (0:ℝ)) ≤ psum biT bfT :=
        psum_mono (fun _ => le_rfl) hT2
          (by show (Function.support fun _ : FinitePlace K => (0:ℝ)).Finite; simp) hT3
      linarith
    have : C.G * (C.n * log (C.w0 C.α) - D1 * logM C.α) =
        C.n * C.G * log (C.w0 C.α) - D1 * C.G * logM C.α := by ring
    linarith
  · -- the real place
    have hx : C.w0.1 C.x ≤ 1 := C.abv_x_le_one C.hα1.le
    have h1 : C.w0.1 s ≤ C.w0.1 (T.eval C.x) := by
      rw [hTx, map_mul]
      exact le_mul_of_one_le_right (C.w0.1.nonneg _) hgap
    have h2 : C.w0.1 (T.eval C.x) ≤ C.w0.1 C.x ^ C.n * ((M + 1) * exp (biT C.w0)) := by
      rw [hW, eval_mul, eval_pow, eval_X, map_mul, map_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abv_eval_le_of_le_one C C.w0.1 hWd hx).trans ?_
      rw [hpW]
      exact mul_le_mul (cf_le_succ _ M) (hT4 C.w0) (pnorm_nonneg _ _) (by positivity)
    have h3 := log_le_of_le_pow_mul (C.w0.1.pos hax) (C.w0.1.pos C.x_ne_zero) (h1.trans h2)
      (by positivity)
    rw [C.log_abv_x C.w0.1] at h3
    have := ha1 C.w0
    show log (C.w0.1 s) ≤ -(C.n : ℝ) * (C.G : ℝ) * log (C.w0.1 C.α) + Γi C.w0
    simp only [Γi]
    nlinarith
  · intro w hw hwα
    have hx : w.1 C.x ≤ 1 := C.abv_x_le_one hwα.le
    have h := (abv_eval_le_of_le_one C w.1 had hx).trans
      (mul_le_mul (cf_le_succ _ D1) (ha4 w) (pnorm_nonneg _ _) (by positivity))
    have := Real.log_le_log (w.1.pos hax) h
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at this
    have := hT1 w
    show log (w.1 s) ≤ (0 : ℝ) * (C.G : ℝ) * (-log (w.1 C.α)) + Γi w
    simp only [Γi, zero_mul, zero_add]
    linarith
  · intro w hwα
    have hx1 : 1 ≤ w.1 C.x := C.one_le_abv_x (C.abv_α_pos w.1) hwα
    have h := abv_eval_le w.1 a had C.x
    rw [max_eq_right hx1] at h
    have h' : w.1 s ≤ w.1 C.x ^ D1 * ((D1 + 1) * exp (bia w)) := by
      refine h.trans ?_
      have := mul_le_mul (cf_le_succ w.1 D1) (mul_le_mul_of_nonneg_right (ha4 w)
        (pow_nonneg (w.1.nonneg C.x) D1)) (mul_nonneg (pnorm_nonneg _ _)
          (pow_nonneg (w.1.nonneg C.x) D1)) (by positivity)
      linarith
    have h3 := log_le_of_le_pow_mul (w.1.pos hax) (w.1.pos C.x_ne_zero) h' (by positivity)
    rw [C.log_abv_x w.1] at h3
    have := hT1 w
    show log (w.1 s) ≤ (D1 : ℝ) * (C.G : ℝ) * (-log (w.1 C.α)) + Γi w
    simp only [Γi]
    nlinarith
  · intro v hvα
    have hx : v.1 C.x ≤ 1 := C.abv_x_le_one hvα.le
    have h := (abv_eval_le_of_le_one C v.1 had hx)
    rw [cf_of_nonarch (finitePlace_nonarch v), one_mul] at h
    have := Real.log_le_log (v.1.pos hax) (h.trans (ha5 v))
    rw [log_exp] at this
    show log (v.1 s) ≤ (0 : ℝ) * (C.G : ℝ) * (-log (v.1 C.α)) + bfa v
    simp only [zero_mul, zero_add]
    linarith
  · intro v hvα
    have hx1 : 1 ≤ v.1 C.x := C.one_le_abv_x (C.abv_α_pos v.1) hvα
    have h := abv_eval_le v.1 a had C.x
    rw [max_eq_right hx1, cf_of_nonarch (finitePlace_nonarch v), one_mul] at h
    have h' : v.1 s ≤ v.1 C.x ^ D1 * (1 * exp (bfa v)) := by
      rw [one_mul, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (ha5 v) (pow_nonneg (v.1.nonneg C.x) D1))
    have h3 := log_le_of_le_pow_mul (v.1.pos hax) (v.1.pos C.x_ne_zero) h' one_pos
    rw [C.log_abv_x v.1, log_one] at h3
    show log (v.1 s) ≤ (D1 : ℝ) * (C.G : ℝ) * (-log (v.1 C.α)) + bfa v
    nlinarith
end CoreData

end Astra.Fourier
