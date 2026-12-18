import Astra.LiftingCore

/-!
# The lifting step: `LiftGoal K`

Second bullet of Section 4 of `papers/ALGEBRAIC-POWERS.md` for an arbitrary bounded degree
`t` in `Y`.  If `R(x, y) = 0` then, by `f(x) - y = x^n z`,
`R(x, f(x)) = R(x, f(x)) - R(x, y) = x^n z · q`, where `q` is the divided difference
`∑_j R_j(x) ∑_{i<j} f(x)^i y^{j-1-i}`.  At the expanding places `q` is bounded through the
coefficient heights of `R` and the local bounds on `f` and `y`; the product formula applied to
the first nonzero coefficient of `R(X, f(X))` (`CoreData.X_pow_dvd_of_elt`) then gives
`X^n ∣ R(X, f(X))`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma hasFiniteSupport_fsum {ι : Type*} (s : Finset ι) (bf : ι → FinitePlace K → ℝ)
    (h : ∀ j, Function.HasFiniteSupport (bf j)) :
    Function.HasFiniteSupport (fun v => ∑ j ∈ s, bf j v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero_support
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact support_add_finite (h a) ih

lemma psum_fsum {ι : Type*} (s : Finset ι) (bi : ι → InfinitePlace K → ℝ)
    (bf : ι → FinitePlace K → ℝ) (h : ∀ j, Function.HasFiniteSupport (bf j)) :
    psum (fun w => ∑ j ∈ s, bi j w) (fun v => ∑ j ∈ s, bf j v) = ∑ j ∈ s, psum (bi j) (bf j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psum]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have := psum_add (bi a) (fun w => ∑ j ∈ s, bi j w) (bf a) (fun v => ∑ j ∈ s, bf j v) (h a)
      (hasFiniteSupport_fsum s bf h)
    rw [← ih, ← this]
    rfl

lemma psum_const_add (c : ℝ) (gf : FinitePlace K → ℝ) :
    psum (fun _ : InfinitePlace K => c) gf = Module.finrank ℚ K * c + ∑ᶠ v, gf v := by
  unfold psum
  rw [← Finset.sum_mul, sum_mult_real]

lemma log_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : log (u + 1) ≤ u := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1); linarith

/-- Height of `R(X, f(X))`. -/
lemma htLe_eval_bi (R : BiPoly K) (f : K[X]) {t n : ℕ} {H : ℝ} (hRt : R.natDegree ≤ t)
    (hRn : ∀ j, (R.coeff j).natDegree ≤ n) (hRH : ∀ j, HtLe (R.coeff j) H) (hfH : HtLe f H)
    (hfn : f.natDegree ≤ n) :
    HtLe (R.eval f) ((t + 1) * ((t + 1) * H + Module.finrank ℚ K * t ^ 2 * n +
      Module.finrank ℚ K * n) + (t + 1) * (Module.finrank ℚ K * log 2)) := by
  set k : ℝ := (Module.finrank ℚ K : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hH : 0 ≤ H := hfH.nonneg
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hRt)]
  have hs := HtLe.sum (Finset.range (t + 1)) (fun j => R.coeff j * f ^ j)
    (fun _ => (t + 1) * H + k * t ^ 2 * n + k * n) (fun j hj => ?_)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast at hs
    exact hs
  · have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
    have hp := hfH.pow hfn j
    have hm := (hRH j).mul (hRn j) hp
    refine hm.mono ?_
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have l1 : log ((j : ℝ) * n + 1) ≤ t * n := by
      refine (log_le_self_of_nonneg (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right hjt' hn0
    have l2 : log ((n : ℝ) + 1) ≤ n := log_le_self_of_nonneg hn0
    have e1 : (j : ℝ) * (H + k * log ((j : ℝ) * n + 1)) ≤ t * (H + k * (t * n)) :=
      mul_le_mul hjt' (by nlinarith) (by
        have : 0 ≤ log ((j : ℝ) * n + 1) := log_nonneg (by nlinarith)
        positivity) (Nat.cast_nonneg t)
    have e2 := mul_le_mul_of_nonneg_left l2 hk
    nlinarith

namespace CoreData

variable (C : CoreData K)

/-- The divided difference `∑_j R_j(x) ∑_{i<j} f(x)^i y^{j-1-i}`. -/
def divDiff (R : BiPoly K) (t : ℕ) : K :=
  ∑ j ∈ Finset.range (t + 1), (R.coeff j).eval C.x *
    ∑ i ∈ Finset.range j, (C.f.eval C.x) ^ i * C.y ^ (j - 1 - i)

lemma eval_eq_divDiff (R : BiPoly K) {t : ℕ} (hRt : R.natDegree ≤ t)
    (hev : ev2 R C.x C.y = 0) :
    (R.eval C.f).eval C.x = C.divDiff R t * (C.x ^ C.n * C.z) := by
  have h := ev2_sub_eq R hRt C.x (C.f.eval C.x) C.y
  rw [hev, sub_zero, ← eval_eval_eq_ev2] at h
  rw [h, divDiff]
  have : C.f.eval C.x - C.y = C.x ^ C.n * C.z := C.hxyz
  rw [this]; ring

/-- The divided difference at an infinite expanding place. -/
lemma abv_divDiff_inf (R : BiPoly K) (t : ℕ)
    (hRn : ∀ j, (R.coeff j).natDegree ≤ C.n) (w : InfinitePlace K) (hw : w ≠ C.w0)
    (hwα : 1 < w C.α) {S : ℝ} (hS : ∀ j, pnorm w.1 (R.coeff j) ≤ exp S) :
    w (C.divDiff R t) ≤ exp (S + (2 * t + (t + 1) * C.n + t * C.Λ)) := by
  have hx : w.1 C.x ≤ 1 := C.abv_x_le_one hwα.le
  have hn1 : (1 : ℝ) ≤ C.n := by exact_mod_cast C.hn
  set Mx : ℝ := C.n * exp C.Λ
  have hM1 : 1 ≤ Mx := one_le_mul_of_one_le_of_one_le hn1 (one_le_exp C.hΛ)
  have hMf : max 1 (w.1 (C.f.eval C.x)) ≤ Mx := by
    refine max_le hM1 ?_
    have h := abv_eval_le w.1 C.f (d := C.n - 1) (by have := C.hfdeg; omega) C.x
    rw [max_eq_left hx, one_pow, mul_one] at h
    refine h.trans (mul_le_mul ?_ (C.hfI w) (pnorm_nonneg _ _) (by positivity))
    refine (cf_le _ _).trans ?_
    have : C.n - 1 + 1 = C.n := by have := C.hn; omega
    rw [this]; exact_mod_cast max_le C.hn le_rfl
  have hMy : max 1 (w.1 C.y) ≤ Mx := by
    refine max_le hM1 ((C.hyI w hw).trans ?_)
    exact le_mul_of_one_le_left (exp_pos _).le hn1
  have hS0 : 0 ≤ exp S := (exp_pos _).le
  set B : ℝ := (C.n + 1) * exp S * ((t + 1) * Mx ^ t)
  have hB : 0 ≤ B := by positivity
  have h1 : w (C.divDiff R t) ≤ cf w.1 (Finset.range (t + 1)).card * B := by
    refine abv_sum_le_cf w.1 _ _ hB (fun j hj => ?_)
    have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_mul]
    refine mul_le_mul ?_ ?_ (w.1.nonneg _) (by positivity)
    · refine (abv_eval_le w.1 _ (hRn j) C.x).trans ?_
      rw [max_eq_left hx, one_pow, mul_one]
      exact mul_le_mul (cf_le_succ _ _) (hS j) (pnorm_nonneg _ _) (by positivity)
    · refine (abv_geom_le w.1 _ _ j hMf hMy).trans ?_
      refine mul_le_mul ?_ (pow_le_pow_right₀ hM1 (by omega)) (by positivity) (by positivity)
      refine (cf_mono w.1 (by omega : j ≤ t + 1)).trans ?_
      exact_mod_cast cf_le_succ w.1 t
  rw [Finset.card_range] at h1
  have h2 : cf w.1 (t + 1) ≤ t + 1 := by
    have := cf_le_succ w.1 t; exact_mod_cast this
  have ht1 : (t : ℝ) + 1 ≤ exp t := by linarith [add_one_le_exp (t : ℝ)]
  have hn2 : (C.n : ℝ) + 1 ≤ exp C.n := by linarith [add_one_le_exp (C.n : ℝ)]
  have hMx : Mx ^ t ≤ exp (t * (C.n + C.Λ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [exp_add]; exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) t
  calc w (C.divDiff R t) ≤ (t + 1) * B := h1.trans (mul_le_mul_of_nonneg_right h2 hB)
    _ ≤ exp t * ((exp C.n) * exp S * (exp t * exp (t * (C.n + C.Λ)))) := by
        simp only [B]; gcongr
    _ = exp (S + (2 * t + (t + 1) * C.n + t * C.Λ)) := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring

/-- The divided difference at a finite expanding place. -/
lemma abv_divDiff_fin (R : BiPoly K) (t : ℕ)
    (hRn : ∀ j, (R.coeff j).natDegree ≤ C.n) (v : FinitePlace K)
    (hvα : 1 < v C.α) {S : ℝ} (hS : ∀ j, pnorm v.1 (R.coeff j) ≤ exp S) :
    v (C.divDiff R t) ≤ exp (S + ((C.d0 * t : ℕ) : ℝ) * log⁺ (v C.α)) := by
  have hna := finitePlace_nonarch v
  have hx : v.1 C.x ≤ 1 := C.abv_x_le_one hvα.le
  set Mx : ℝ := max 1 (v C.α) ^ C.d0
  have hM1 : 1 ≤ Mx := one_le_pow₀ (le_max_left _ _)
  have hMf : max 1 (v.1 (C.f.eval C.x)) ≤ Mx := by
    refine max_le hM1 ?_
    have h := abv_eval_le v.1 C.f (d := C.n - 1) (by have := C.hfdeg; omega) C.x
    rw [max_eq_left hx, one_pow, mul_one, cf_of_nonarch hna, one_mul] at h
    refine (h.trans (C.hfF v)).trans (le_trans (le_of_eq ?_) hM1)
    have : v C.α⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hvα.le
    rw [max_eq_left this, one_pow]
  have hMy : max 1 (v.1 C.y) ≤ Mx := max_le hM1 (C.hyF v)
  have hS0 : 0 ≤ exp S := (exp_pos _).le
  have h1 : v (C.divDiff R t) ≤ cf v.1 (Finset.range (t + 1)).card * (exp S * Mx ^ t) := by
    refine abv_sum_le_cf v.1 _ _ (by positivity) (fun j hj => ?_)
    have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_mul]
    refine mul_le_mul ?_ ?_ (v.1.nonneg _) hS0
    · refine (abv_eval_le v.1 _ (hRn j) C.x).trans ?_
      rw [max_eq_left hx, one_pow, mul_one, cf_of_nonarch hna, one_mul]
      exact hS j
    · refine (abv_geom_le v.1 _ _ j hMf hMy).trans ?_
      rw [cf_of_nonarch hna, one_mul]
      exact pow_le_pow_right₀ hM1 (by omega)
  rw [cf_of_nonarch hna, one_mul] at h1
  refine h1.trans (le_of_eq ?_)
  rw [exp_add]; congr 1
  simp only [Mx]; rw [← pow_mul, max_one_pow_exp (v C.α) (by exact v.1.nonneg C.α)]

end CoreData

/-- **The lifting step** (second bullet of Section 4, any bounded degree). -/
theorem liftGoal : LiftGoal K := by
  intro t
  set k : ℝ := (Module.finrank ℚ K : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨3 * (k + 1) * ((t : ℝ) + 2) ^ 3, by positivity, ?_⟩
  intro cd R H hRt hRn hRH hfH hev hbig
  choose bi bf hbi0 hbf0 hbfs hbiR hbfR hpsR using hRH
  have hH : 0 ≤ H := hfH.nonneg
  have hfn : cd.f.natDegree ≤ cd.n := cd.hfdeg.le
  have hT := htLe_eval_bi R cd.f hRt hRn (fun j => (⟨bi j, bf j, hbi0 j, hbf0 j, hbfs j, hbiR j,
    hbfR j, hpsR j⟩ : HtLe (R.coeff j) H)) hfH hfn
  have hTd : (R.eval cd.f).natDegree ≤ cd.n + t * cd.n := natDegree_eval_le R hRt hRn cd.f hfn
  set c : ℝ := 2 * t + (t + 1) * cd.n + t * cd.Λ
  have hc : 0 ≤ c := by have := cd.hΛ; positivity
  set Si : InfinitePlace K → ℝ := fun w => ∑ j ∈ Finset.range (t + 1), bi j w
  set Sf : FinitePlace K → ℝ := fun v => ∑ j ∈ Finset.range (t + 1), bf j v
  set Pf : FinitePlace K → ℝ := fun v => ((cd.d0 * t : ℕ) : ℝ) * log⁺ (v cd.α)
  have hSi0 : ∀ w, 0 ≤ Si w := fun w => Finset.sum_nonneg (fun j _ => hbi0 j w)
  have hSf0 : ∀ v, 0 ≤ Sf v := fun v => Finset.sum_nonneg (fun j _ => hbf0 j v)
  have hSfs : Function.HasFiniteSupport Sf := hasFiniteSupport_fsum _ bf hbfs
  have hPfs : Function.HasFiniteSupport Pf := posLog_α_support cd.α (cd.d0 * t)
  have hbiS : ∀ w j, j ≤ t → bi j w ≤ Si w := fun w j hj =>
    Finset.single_le_sum (f := fun j => bi j w) (fun j _ => hbi0 j w)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hbfS : ∀ v j, j ≤ t → bf j v ≤ Sf v := fun v j hj =>
    Finset.single_le_sum (f := fun j => bf j v) (fun j _ => hbf0 j v)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  -- coefficients beyond `t` vanish
  have hcoef : ∀ j, t < j → R.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hRt hj)
  have hSiR : ∀ w j, pnorm w.1 (R.coeff j) ≤ exp (Si w) := by
    intro w j
    by_cases hj : j ≤ t
    · exact (hbiR j w).trans (exp_le_exp.mpr (hbiS w j hj))
    · rw [hcoef j (not_le.mp hj), pnorm_zero]; exact (exp_pos _).le
  have hSfR : ∀ v j, pnorm v.1 (R.coeff j) ≤ exp (Sf v) := by
    intro v j
    by_cases hj : j ≤ t
    · exact (hbfR j v).trans (exp_le_exp.mpr (hbfS v j hj))
    · rw [hcoef j (not_le.mp hj), pnorm_zero]; exact (exp_pos _).le
  refine cd.X_pow_dvd_of_elt hT hTd (cd.eval_eq_divDiff R hRt hev)
    (fun w => Si w + c) (fun v => Sf v + Pf v) (fun w => by have := hSi0 w; positivity)
    (fun v => add_nonneg (hSf0 v) (mul_nonneg (Nat.cast_nonneg _) posLog_nonneg))
    (support_add_finite hSfs hPfs)
    (fun w hw hwα => cd.abv_divDiff_inf R t hRn w hw hwα (hSiR w))
    (fun v hvα => cd.abv_divDiff_fin R t hRn v hvα (hSfR v)) ?_
  -- the constants
  have hps : psum (fun w => Si w + c) (fun v => Sf v + Pf v) ≤
      (t + 1) * H + k * c + ((cd.d0 * t : ℕ) : ℝ) * logM cd.α := by
    have e1 : psum (fun w => Si w + c) (fun v => Sf v + Pf v) =
        psum Si Sf + psum (fun _ => c) Pf := psum_add Si (fun _ => c) Sf Pf hSfs hPfs
    have e2 : psum Si Sf = ∑ j ∈ Finset.range (t + 1), psum (bi j) (bf j) :=
      psum_fsum _ bi bf hbfs
    have e3 : ∑ j ∈ Finset.range (t + 1), psum (bi j) (bf j) ≤ (t + 1) * H := by
      have := Finset.sum_le_sum (s := Finset.range (t + 1)) (fun j _ => hpsR j)
      simpa using this
    have e4 := psum_const_add c Pf
    have e5 := finsum_d_posLog_le cd.α (cd.d0 * t)
    rw [e1, e2, e4]
    linarith
  set L : ℝ := logM cd.α
  have hL : 0 ≤ L := logM_nonneg _
  have hn1 : (1 : ℝ) ≤ cd.n := by exact_mod_cast cd.hn
  have hΛ := cd.hΛ
  have hd0 : (0 : ℝ) ≤ cd.d0 := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hlg : log (2 * (((cd.n + t * cd.n : ℕ) : ℝ) + 1)) ≤ 2 * (cd.n + t * cd.n) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity :
      (0:ℝ) < 2 * (((cd.n + t * cd.n : ℕ) : ℝ) + 1))
    push_cast at this ⊢; linarith
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have k1 := mul_le_mul_of_nonneg_left hlg hk
  have k2 := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0:ℝ) ≤ (t + 1) * k)
  have hd0L : 0 ≤ (cd.d0 : ℝ) * L := mul_nonneg hd0 hL
  -- the coefficientwise comparison with `C₀`
  set P : ℝ := ((t : ℝ) + 2) ^ 3
  set C0 : ℝ := 3 * (k + 1) * ((t : ℝ) + 2) ^ 3
  have hC0 : C0 = 3 * k * P + 3 * P := by simp only [C0, P]; ring
  have hP0 : 0 ≤ P := by positivity
  have hkP : 0 ≤ k * P := mul_nonneg hk hP0
  have p1 : (t + 1) * (t + 2) ≤ P := by
    simp only [P]; nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  have p2 : (t + 1) * (t ^ 2 + 4) ≤ 3 * P := by
    simp only [P]; nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  have p3 : 3 * t + 3 ≤ P := by
    simp only [P]; nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  have p4 : (t : ℝ) + 1 ≤ P := by linarith
  have q1 : 0 ≤ (C0 - (t + 1) * (t + 2)) * H := mul_nonneg (by linarith) hH
  have q2 : 0 ≤ (C0 - k * ((t + 1) * (t ^ 2 + 4))) * cd.n := by
    refine mul_nonneg ?_ (by linarith)
    have := mul_le_mul_of_nonneg_left p2 hk; linarith
  have q3 : 0 ≤ C0 - k * (3 * t + 3) := by
    have := mul_le_mul_of_nonneg_left p3 hk; linarith
  have q4 : 0 ≤ (C0 - k * (t + 1)) * cd.Λ := by
    refine mul_nonneg ?_ hΛ
    have := mul_le_mul_of_nonneg_left p4 hk; linarith
  have q5 : 0 ≤ (C0 - (t + 1)) * (cd.d0 * L) := mul_nonneg (by linarith) hd0L
  have hfinal : (↑t + 1) * ((↑t + 1) * H + k * ↑t ^ 2 * ↑cd.n + k * ↑cd.n) +
      (↑t + 1) * (k * log 2) + ((t + 1) * H + k * c + ((cd.d0 * t : ℕ) : ℝ) * L) +
      k * (log (2 * (((cd.n + t * cd.n : ℕ) : ℝ) + 1)) + cd.Λ) + cd.d0 * L ≤
      C0 * (H + cd.n + 1 + cd.Λ + cd.d0 * L) := by
    have hcastL : ((cd.d0 * t : ℕ) : ℝ) * L = cd.d0 * t * L := by push_cast; ring
    simp only [c]
    linarith
  linarith [hfinal, hps, hbig]

end Astra.Fourier
