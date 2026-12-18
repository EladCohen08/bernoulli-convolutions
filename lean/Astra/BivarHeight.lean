import Astra.Fourier.FiniteHeight
import Astra.Fourier.Gelfond

/-!
# Heights of normalized bivariate factors (ALGEBRAIC-POWERS §4, (5), the factor step)

For `P ∈ K[X][Y]` (`BiPoly K`) with `deg_Y P ≤ t`, every coefficient `P_j ∈ K[X]` of degree
`≤ n` and height `≤ Λ`, and a factor `Q ∣ P` normalized so that some coefficient of some
`Q_i` equals `1`, every `Q_j` has degree `≤ n` and height `≤ C(K,t) (Λ + n + 1)` with
`C(K,t) = (1 + 3[K:ℚ]) (t + 1)`.

Proof.
* `X`-degree: `Bivariate.swap` turns `deg_X` into `deg_Y`; divisibility bounds it.
* Kronecker substitution `kron p = p(X, X^(n+1))`: a ring hom, injective on coefficient
  data of degree `≤ n`, with `(kron p).coeff ((n+1) i + j) = (p_i).coeff j`.
* A normalized form of Gelfond's inequality: `p = g q`, `q` with a coefficient `1`.
  Local factor inequalities `‖q‖_v |lead g|_v ≤ c_v ‖p‖_v` (from `Gelfond.lean`) and the
  product formula on `lead g` remove the cofactor; `‖q‖_v ≥ 1` keeps local bounds nonnegative.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

/-! ### Swapping variables -/

lemma bivar_coeff_swap (p : BiPoly K) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial m f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial k r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : m = i <;> by_cases h2 : k = j <;> simp [h1, h2]

lemma bivar_natDegree_swap_le {p : BiPoly K} {n : ℕ} (h : ∀ i, (p.coeff i).natDegree ≤ n) :
    (Bivariate.swap p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
  ext i
  rw [bivar_coeff_swap, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) (by exact_mod_cast hj))

lemma bivar_coeff_natDegree_le {p : BiPoly K} {n : ℕ} (h : (Bivariate.swap p).natDegree ≤ n)
    (i : ℕ) : (p.coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
  rw [← bivar_coeff_swap, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (by exact_mod_cast hj)),
    coeff_zero]

/-- The `X`-degree of a factor is at most the `X`-degree of the product. -/
lemma bivar_dvd_coeff_natDegree_le {P Q : BiPoly K} {n : ℕ} (hP0 : P ≠ 0)
    (hPn : ∀ i, (P.coeff i).natDegree ≤ n) (hdvd : Q ∣ P) (i : ℕ) :
    (Q.coeff i).natDegree ≤ n := by
  refine bivar_coeff_natDegree_le ?_ i
  have hs : Bivariate.swap Q ∣ Bivariate.swap P := map_dvd (Bivariate.swap (R := K)).toRingHom hdvd
  have hs0 : Bivariate.swap P ≠ 0 := by
    intro h0; apply hP0
    rw [← Bivariate.swap_swap_apply P, h0, map_zero]
  exact (natDegree_le_of_dvd hs hs0).trans (bivar_natDegree_swap_le hPn)

/-! ### Kronecker substitution -/

/-- `kron n p = p(X, X^(n+1))`. -/
def kron (n : ℕ) (p : BiPoly K) : K[X] := p.eval (X ^ (n + 1))

lemma kron_mul (n : ℕ) (p q : BiPoly K) : kron n (p * q) = kron n p * kron n q := eval_mul

lemma kron_eq_sum (n : ℕ) (p : BiPoly K) {t : ℕ} (ht : p.natDegree ≤ t) :
    kron n p = ∑ i ∈ Finset.range (t + 1), X ^ ((n + 1) * i) * p.coeff i := by
  unfold kron
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ht)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← pow_mul, mul_comm]

lemma kron_coeff (n : ℕ) {p : BiPoly K} (h : ∀ i, (p.coeff i).natDegree ≤ n) (k : ℕ) :
    (kron n p).coeff k = (p.coeff (k / (n + 1))).coeff (k % (n + 1)) := by
  rw [kron_eq_sum n p le_rfl, finsetSum_coeff]
  have hdm := Nat.div_add_mod k (n + 1)
  have hmod : k % (n + 1) < n + 1 := Nat.mod_lt k (by omega)
  have hterm : ∀ i, (X ^ ((n + 1) * i) * p.coeff i).coeff k =
      if (n + 1) * i ≤ k then (p.coeff i).coeff (k - (n + 1) * i) else 0 := by
    intro i; rw [mul_comm, coeff_mul_X_pow']
  simp only [hterm]
  rw [Finset.sum_eq_single (k / (n + 1))]
  · have hle : (n + 1) * (k / (n + 1)) ≤ k := Nat.mul_div_le k (n + 1)
    simp only [hle, ite_true]
    congr 1; omega
  · intro i _ hi
    split_ifs with hik
    · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) ?_)
      have : i < k / (n + 1) := by
        rcases Nat.lt_or_gt_of_ne hi with h1 | h1
        · exact h1
        · exfalso
          have : (n + 1) * (k / (n + 1) + 1) ≤ (n + 1) * i := Nat.mul_le_mul_left _ h1
          rw [mul_add, mul_one] at this; omega
      have : (n + 1) * (i + 1) ≤ (n + 1) * (k / (n + 1)) := Nat.mul_le_mul_left _ this
      rw [mul_add, mul_one] at this; omega
    · rfl
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    have h0 : p.coeff (k / (n + 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

lemma kron_coeff_mk (n : ℕ) {p : BiPoly K} (h : ∀ i, (p.coeff i).natDegree ≤ n) (i : ℕ)
    {j : ℕ} (hj : j ≤ n) : (kron n p).coeff ((n + 1) * i + j) = (p.coeff i).coeff j := by
  rw [kron_coeff n h]
  have h1 : ((n + 1) * i + j) / (n + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      zero_add]
  have h2 : ((n + 1) * i + j) % (n + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

lemma kron_ne_zero (n : ℕ) {p : BiPoly K} (h : ∀ i, (p.coeff i).natDegree ≤ n) (hp : p ≠ 0) :
    kron n p ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p.coeff i ≠ 0 := ⟨p.natDegree, leadingCoeff_ne_zero.mpr hp⟩
  obtain ⟨j, hj⟩ : ∃ j, (p.coeff i).coeff j ≠ 0 :=
    ⟨(p.coeff i).natDegree, leadingCoeff_ne_zero.mpr hi⟩
  have hjn : j ≤ n := le_trans (le_natDegree_of_ne_zero hj) (h i)
  intro h0
  apply hj
  rw [← kron_coeff_mk n h i hjn, h0, coeff_zero]

lemma kron_natDegree_le (n : ℕ) {p : BiPoly K} (h : ∀ i, (p.coeff i).natDegree ≤ n) {t : ℕ}
    (ht : p.natDegree ≤ t) : (kron n p).natDegree ≤ (n + 1) * (t + 1) := by
  rw [kron_eq_sum n p ht]
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X_pow]
  have := h i
  have : (n + 1) * i ≤ (n + 1) * t := Nat.mul_le_mul_left _ hi'
  nlinarith

/-- Each coefficient polynomial has norm at most that of the Kronecker image. -/
lemma pnorm_coeff_le_kron (v : AbsoluteValue K ℝ) (n : ℕ) {p : BiPoly K}
    (h : ∀ i, (p.coeff i).natDegree ≤ n) (i : ℕ) : pnorm v (p.coeff i) ≤ pnorm v (kron n p) := by
  refine pnorm_le v (pnorm_nonneg v _) (fun j => ?_)
  by_cases hj : j ≤ n
  · rw [← kron_coeff_mk n h i hj]; exact le_pnorm v _ _
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) (by omega)), map_zero]
    exact pnorm_nonneg v _

lemma HtLe.of_kron {n : ℕ} {p : BiPoly K} (h : ∀ i, (p.coeff i).natDegree ≤ n) {Λ : ℝ}
    (hk : HtLe (kron n p) Λ) (i : ℕ) : HtLe (p.coeff i) Λ := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := hk
  exact ⟨bi, bf, h1, h2, h3, fun w => (pnorm_coeff_le_kron w.1 n h i).trans (h4 w),
    fun v => (pnorm_coeff_le_kron v.1 n h i).trans (h5 v), h6⟩

lemma HtLe.X_pow_mul {p : K[X]} {Λ : ℝ} (h : HtLe p Λ) (k : ℕ) : HtLe (X ^ k * p) Λ := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨bi, bf, h1, h2, h3, fun w => by rw [pnorm_X_pow_mul]; exact h4 w,
    fun v => by rw [pnorm_X_pow_mul]; exact h5 v, h6⟩

lemma HtLe.kron {n t : ℕ} {p : BiPoly K} (ht : p.natDegree ≤ t) {Λ : ℝ}
    (h : ∀ i, HtLe (p.coeff i) Λ) :
    HtLe (kron n p) ((t + 1) * Λ + (t + 1) * (Module.finrank ℚ K * log 2)) := by
  rw [kron_eq_sum n p ht]
  have := HtLe.sum (Finset.range (t + 1)) (fun i => X ^ ((n + 1) * i) * p.coeff i) (fun _ => Λ)
    (fun i _ => (h i).X_pow_mul _)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast at this
  exact this

/-! ### Gelfond's inequality for a normalized factor -/

lemma one_le_pnorm_of_coeff_eq_one (v : AbsoluteValue K ℝ) {q : K[X]} {k : ℕ}
    (hk : q.coeff k = 1) : 1 ≤ pnorm v q := by
  have := le_pnorm v q k
  rwa [hk, map_one] at this

lemma psum_neg_log_eq_zero {x : K} (hx : x ≠ 0) :
    psum (fun w => -log (w x)) (fun v => -log (v x)) = 0 := by
  have h := psum_log_eq_zero hx
  unfold psum at h ⊢
  rw [finsum_neg_distrib]
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Gelfond's inequality for a normalized factor**: `p = g q`, `p ≠ 0`, `deg p ≤ N`, and
`q` has a coefficient equal to `1`.  No height of the cofactor `g` is needed. -/
lemma HtLe.of_dvd_normalized {p g q : K[X]} {Λ : ℝ} {N : ℕ} (hpq : p = g * q) (hp : p ≠ 0)
    (hN : p.natDegree ≤ N) (hP : HtLe p Λ) {k : ℕ} (hk : q.coeff k = 1) :
    HtLe q (Λ + Module.finrank ℚ K * (2 * N)) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hpq; exact hp hpq
  set l := g.leadingCoeff with hl_def
  have hl0 : l ≠ 0 := leadingCoeff_ne_zero.mpr hg
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := hP
  have hcN : (2 : ℝ) ^ p.natDegree * (p.natDegree + 1) ≤ exp (2 * N) := by
    refine le_trans ?_ (two_pow_mul_le_exp N)
    have : (p.natDegree : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hN) (by linarith) (by positivity)
      (by positivity)
  -- local bounds
  have hinf : ∀ w : InfinitePlace K, pnorm w.1 q ≤ exp (bi w + -log (w l) + 2 * N) := by
    intro w
    have hlw : 0 < w l := w.1.pos hl0
    have h := pnorm_dvd_inf w hpq hp
    have h' : pnorm w.1 q * w l ≤ exp (2 * N) * exp (bi w) :=
      h.trans (mul_le_mul hcN (h4 w) (pnorm_nonneg _ _) (exp_pos _).le)
    rw [exp_add, exp_add, exp_neg, exp_log hlw]
    rw [← le_div_iff₀ hlw] at h'
    calc pnorm w.1 q ≤ exp (2 * N) * exp (bi w) / w l := h'
      _ = _ := by field_simp
  have hfin : ∀ v : FinitePlace K, pnorm v.1 q ≤ exp (bf v + -log (v l)) := by
    intro v
    have hlv : 0 < v l := v.1.pos hl0
    have h := (pnorm_dvd_fin v hpq).trans (h5 v)
    rw [exp_add, exp_neg, exp_log hlv]
    rw [← le_div_iff₀ hlv] at h
    simpa [div_eq_mul_inv] using h
  have hsl : Function.HasFiniteSupport (fun v : FinitePlace K => -log (v l)) := by
    have := finitePlace_log_support_finite hl0
    refine Set.Finite.subset this (fun v hv => ?_)
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hv ⊢; exact hv
  refine ⟨fun w => bi w + -log (w l) + 2 * N, fun v => bf v + -log (v l), ?_, ?_,
    support_add_finite h3 hsl, hinf, hfin, ?_⟩
  · intro w
    have := (one_le_pnorm_of_coeff_eq_one w.1 hk).trans (hinf w)
    have := Real.log_le_log one_pos this
    rwa [log_one, log_exp] at this
  · intro v
    have := (one_le_pnorm_of_coeff_eq_one v.1 hk).trans (hfin v)
    have := Real.log_le_log one_pos this
    rwa [log_one, log_exp] at this
  · rw [psum_add_const _ _ _ _ _ h3 hsl, psum_neg_log_eq_zero hl0]
    linarith

/-! ### The bivariate factor-height step -/

/-- **Factor heights** (§4, (5)): exact form. -/
theorem bivar_factor_height {P Q : BiPoly K} {Λ : ℝ} {n t : ℕ} (hP0 : P ≠ 0)
    (hPt : P.natDegree ≤ t) (hPn : ∀ j, (P.coeff j).natDegree ≤ n)
    (hPh : ∀ j, HtLe (P.coeff j) Λ) (hdvd : Q ∣ P) (hQ : ∃ i j, (Q.coeff i).coeff j = 1) (j : ℕ) :
    (Q.coeff j).natDegree ≤ n ∧
      HtLe (Q.coeff j) ((t + 1) * Λ + (t + 1) * (Module.finrank ℚ K * log 2) +
        Module.finrank ℚ K * (2 * ((n + 1) * (t + 1) : ℕ))) := by
  have hQn := bivar_dvd_coeff_natDegree_le hP0 hPn hdvd
  refine ⟨hQn j, ?_⟩
  obtain ⟨G, hG⟩ := hdvd
  obtain ⟨i0, j0, h1⟩ := hQ
  have hj0 : j0 ≤ n := le_trans (le_natDegree_of_ne_zero (by rw [h1]; exact one_ne_zero))
    (hQn i0)
  have hk : (kron n Q).coeff ((n + 1) * i0 + j0) = 1 := by rw [kron_coeff_mk n hQn i0 hj0, h1]
  have hpq : kron n P = kron n G * kron n Q := by rw [hG, kron_mul, mul_comm]
  have hK := HtLe.of_dvd_normalized hpq (kron_ne_zero n hPn hP0) (kron_natDegree_le n hPn hPt)
    (HtLe.kron (n := n) hPt hPh) hk
  exact HtLe.of_kron hQn hK j

/-- **Factor heights** (§4, (5)), packaged: `C(K,t) = (1 + 3[K:ℚ]) (t + 1)`, independent of `n`,
linear in `t`. -/
theorem bivar_factor_height' {P Q : BiPoly K} {Λ : ℝ} {n t : ℕ} (hP0 : P ≠ 0)
    (hPt : P.natDegree ≤ t) (hPn : ∀ j, (P.coeff j).natDegree ≤ n)
    (hPh : ∀ j, HtLe (P.coeff j) Λ) (hdvd : Q ∣ P) (hQ : ∃ i j, (Q.coeff i).coeff j = 1) (j : ℕ) :
    (Q.coeff j).natDegree ≤ n ∧
      HtLe (Q.coeff j) ((1 + 3 * Module.finrank ℚ K) * (t + 1) * (Λ + n + 1)) := by
  obtain ⟨hd, hH⟩ := bivar_factor_height hP0 hPt hPn hPh hdvd hQ j
  refine ⟨hd, hH.mono ?_⟩
  have hΛ : 0 ≤ Λ := (hPh 0).nonneg
  have hl2 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 ≤ log 2 := log_nonneg (by norm_num)
  set d : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl2 hd0, mul_nonneg hd0 hΛ, mul_nonneg (mul_nonneg hd0 hΛ) ht,
    mul_nonneg hd0 hn, mul_nonneg (mul_nonneg hd0 hn) ht, mul_nonneg hd0 ht, mul_nonneg hΛ ht,
    mul_nonneg hn ht]

end Astra.Fourier
