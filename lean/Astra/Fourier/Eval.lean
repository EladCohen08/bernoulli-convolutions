import Astra.Fourier.Siegel

/-!
# Local bounds for bivariate evaluations

`ev2 P x y = P(x, y)` for `P ∈ K[X][Y]`.  We bound `|P(x,y)|_v` at an arbitrary absolute value,
and, near the approximation `y ≈ f(x)` with `f(x) - y = x^n z` and `X^n ∣ P(X, f(X))`, by
`|x|_v^n` times a controlled factor (the estimates behind equation (6) and Section 4).
-/

noncomputable section

open Polynomial Real

namespace Astra.Fourier

variable {K : Type*} [Field K]

/-- `P(x, y)`. -/
def ev2 (P : BiPoly K) (x y : K) : K := (P.map (evalRingHom x)).eval y

lemma eval_eval_eq_ev2 (P : BiPoly K) (f : K[X]) (x : K) :
    (P.eval f).eval x = ev2 P x (f.eval x) := by
  rw [ev2, eval_map, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]; rfl

lemma ev2_eq_sum (P : BiPoly K) {t : ℕ} (hP : P.natDegree ≤ t) (x y : K) :
    ev2 P x y = ∑ j ∈ Finset.range (t + 1), (P.coeff j).eval x * y ^ j := by
  rw [ev2, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hP))]
  simp [coeff_map]

lemma max_one_nonneg (r : ℝ) : 0 ≤ max 1 r := le_trans zero_le_one (le_max_left _ _)

lemma one_le_max_one (r : ℝ) : 1 ≤ max 1 r := le_max_left _ _

variable (v : AbsoluteValue K ℝ)

/-- General evaluation bound. -/
lemma abv_ev2_le (P : BiPoly K) {t e : ℕ} (hP : P.natDegree ≤ t)
    (he : ∀ j, (P.coeff j).natDegree ≤ e) {bP : ℝ} (hb : ∀ j, pnorm v (P.coeff j) ≤ bP)
    (x y : K) :
    v (ev2 P x y) ≤ cf v (t + 1) * (cf v (e + 1) * (bP * max 1 (v x) ^ e) * max 1 (v y) ^ t) := by
  have hbP : 0 ≤ bP := le_trans (pnorm_nonneg v _) (hb 0)
  rw [ev2_eq_sum P hP]
  have hB : 0 ≤ cf v (e + 1) * (bP * max 1 (v x) ^ e) * max 1 (v y) ^ t := by
    have := cf_nonneg v (e + 1)
    have := max_one_nonneg (v x); have := max_one_nonneg (v y)
    positivity
  refine (abv_sum_le_cf v _ _ hB (fun j hj => ?_)).trans (by simp)
  rw [map_mul, map_pow]
  have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcf := cf_nonneg v (e + 1)
  have hmx := max_one_nonneg (v x)
  refine mul_le_mul ?_ ?_ (pow_nonneg (v.nonneg _) _) (by positivity)
  · refine (abv_eval_le v (P.coeff j) (he j) x).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb j)
      (pow_nonneg (max_one_nonneg _) _)) hcf
  · calc v y ^ j ≤ max 1 (v y) ^ j := pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) j
      _ ≤ max 1 (v y) ^ t := pow_le_pow_right₀ (one_le_max_one _) hj

/-- The difference formula `P(x,y) - P(x,y') = (y - y') · S`. -/
lemma ev2_sub_eq (P : BiPoly K) {t : ℕ} (hP : P.natDegree ≤ t) (x y y' : K) :
    ev2 P x y - ev2 P x y' = (y - y') * ∑ j ∈ Finset.range (t + 1), (P.coeff j).eval x *
      ∑ i ∈ Finset.range j, y ^ i * y' ^ (j - 1 - i) := by
  rw [ev2_eq_sum P hP, ev2_eq_sum P hP, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

lemma abv_geom_le (y y' : K) (j : ℕ) {Mx : ℝ} (hy : max 1 (v y) ≤ Mx)
    (hy' : max 1 (v y') ≤ Mx) :
    v (∑ i ∈ Finset.range j, y ^ i * y' ^ (j - 1 - i)) ≤ cf v j * Mx ^ (j - 1) := by
  have hM : 1 ≤ Mx := le_trans (one_le_max_one _) hy
  refine (abv_sum_le_cf v _ _ (B := Mx ^ (j - 1)) (by positivity) (fun i hi => ?_)).trans
    (by simp)
  have hi : i < j := Finset.mem_range.mp hi
  rw [map_mul, map_pow, map_pow]
  calc v y ^ i * v y' ^ (j - 1 - i) ≤ Mx ^ i * Mx ^ (j - 1 - i) := by
        gcongr
        · exact (le_max_right _ _).trans hy
        · exact (le_max_right _ _).trans hy'
    _ = Mx ^ (j - 1) := by rw [← pow_add]; congr 1; omega

lemma abv_sub_le_cf2 (a b : K) : v (a - b) ≤ cf v 2 * max (v a) (v b) := by
  have h := abv_sum_le_cf v (Finset.univ : Finset (Fin 2)) ![a, -b]
    (le_trans (v.nonneg a) (le_max_left (v a) (v b))) (by
      intro j _
      fin_cases j
      · exact le_max_left _ _
      · simp)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- The bound near the approximation: `|P(x,y)|_v ≤ |x|_v^n · Γ`. -/
lemma abv_ev2_near (P : BiPoly K) {t e n dQ : ℕ} (hP : P.natDegree ≤ t)
    (he : ∀ j, (P.coeff j).natDegree ≤ e) {bP : ℝ} (hb : ∀ j, pnorm v (P.coeff j) ≤ bP)
    (f Q : K[X]) (hQ : P.eval f = X ^ n * Q) (hdQ : Q.natDegree ≤ dQ)
    (x y z : K) (hx : v x ≤ 1) (hxyz : f.eval x - y = x ^ n * z) {Mx : ℝ}
    (hMy : max 1 (v y) ≤ Mx) (hMf : max 1 (v (f.eval x)) ≤ Mx) :
    v (ev2 P x y) ≤ v x ^ n * (cf v 2 * max (cf v (dQ + 1) * pnorm v Q)
      (v z * (cf v (t + 1) * (cf v (e + 1) * bP * (cf v (t + 1) * Mx ^ t))))) := by
  have hbP : 0 ≤ bP := le_trans (pnorm_nonneg v _) (hb 0)
  have hM : 1 ≤ Mx := le_trans (one_le_max_one _) hMy
  have hsplit : ev2 P x y = x ^ n * Q.eval x -
      (f.eval x - y) * ∑ j ∈ Finset.range (t + 1), (P.coeff j).eval x *
        ∑ i ∈ Finset.range j, (f.eval x) ^ i * y ^ (j - 1 - i) := by
    rw [← ev2_sub_eq P hP, ← eval_eval_eq_ev2, hQ, eval_mul, eval_pow, eval_X]
    ring
  rw [hsplit, hxyz]
  refine (abv_sub_le_cf2 v _ _).trans ?_
  rw [map_mul, map_pow, map_mul, map_mul, map_pow]
  have hvx : 0 ≤ v x ^ n := pow_nonneg (v.nonneg _) _
  have hQx : v (Q.eval x) ≤ cf v (dQ + 1) * pnorm v Q := by
    refine (abv_eval_le v Q hdQ x).trans (le_of_eq ?_)
    rw [max_eq_left hx, one_pow, mul_one]
  have hS : v (∑ j ∈ Finset.range (t + 1), (P.coeff j).eval x *
        ∑ i ∈ Finset.range j, (f.eval x) ^ i * y ^ (j - 1 - i)) ≤
      cf v (t + 1) * (cf v (e + 1) * bP * (cf v (t + 1) * Mx ^ t)) := by
    have h0 : 0 ≤ cf v (e + 1) * bP * (cf v (t + 1) * Mx ^ t) := by
      have := cf_nonneg v (e + 1); have := cf_nonneg v (t + 1); positivity
    refine (abv_sum_le_cf v _ _ h0 (fun j hj => ?_)).trans (by simp)
    have hj : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_mul]
    refine mul_le_mul ?_ ?_ (v.nonneg _) (by have := cf_nonneg v (e + 1); positivity)
    · refine (abv_eval_le v (P.coeff j) (he j) x).trans ?_
      rw [max_eq_left hx, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (hb j) (cf_nonneg _ _)
    · refine (abv_geom_le v _ _ j hMf hMy).trans ?_
      exact mul_le_mul (cf_mono v (by omega)) (pow_le_pow_right₀ hM (by omega))
        (by positivity) (cf_nonneg _ _)
  have hz0 := v.nonneg z
  have hc2 := cf_nonneg v 2
  calc cf v 2 * max (v x ^ n * v (eval x Q)) (v x ^ n * v z * v (∑ j ∈ Finset.range (t + 1),
        (P.coeff j).eval x * ∑ i ∈ Finset.range j, (f.eval x) ^ i * y ^ (j - 1 - i)))
      ≤ cf v 2 * max (v x ^ n * (cf v (dQ + 1) * pnorm v Q)) (v x ^ n * v z *
          (cf v (t + 1) * (cf v (e + 1) * bP * (cf v (t + 1) * Mx ^ t)))) := by
        gcongr
    _ = _ := by
        rw [mul_assoc (v x ^ n) (v z), ← mul_max_of_nonneg _ _ hvx]
        ring

end Astra.Fourier
