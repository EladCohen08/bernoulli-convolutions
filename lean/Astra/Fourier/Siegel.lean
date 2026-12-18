import Astra.Fourier.PolyNorm

/-!
# Auxiliary polynomials, equation (4)

From Mathlib's Siegel lemma over a number field (`house.exists_ne_zero_int_vec_house_le`) we
build, for `g ∈ 𝓞_K[X]` of degree `< n`, `d ∈ 𝓞_K ∖ {0}` and `f = g / d`, a nonzero
`P ∈ K[X][Y]` with `deg_Y P ≤ t`, `deg_X P ≤ e`, `X^n ∣ P(X, f(X))`, all coefficients integral
and with house at most `C (C q A)^{n/(q-n)}`, where `q = (t+1)(e+1) > n` and
`A = (n · H_g · H_d)^t`.
-/

noncomputable section

open Polynomial NumberField

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma place_le_house (w : InfinitePlace K) (z : K) : w z ≤ house z := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house z _

lemma house_le_of_places {z : K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace K, w z ≤ B) :
    house z ≤ B := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : K →+* ℂ => ‖φ z‖₊) ≤ ⟨B, hB⟩ := by
    refine Finset.sup'_le _ _ (fun φ _ => ?_)
    have := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at this
    exact_mod_cast this
  exact_mod_cast this

lemma finitePlace_le_one_of_int (v : FinitePlace K) (z : 𝓞 K) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K (FinitePlace.maximalIdeal v) z

lemma rpow_bound_abs (c q A e : ℝ) (hq : 0 ≤ q) (hA : 0 ≤ A) :
    c * (c * q * A) ^ e ≤ |c| * (|c| * q * A) ^ e := by
  calc c * (c * q * A) ^ e ≤ |c * (c * q * A) ^ e| := le_abs_self _
    _ = |c| * |(c * q * A) ^ e| := abs_mul _ _
    _ ≤ |c| * |c * q * A| ^ e := mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _)
        (abs_nonneg _)
    _ = |c| * (|c| * q * A) ^ e := by rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hA]

variable (K) in
/-- Siegel's lemma over `K` with a constant whose sign is known. -/
lemma siegel_const : ∃ c : ℝ, 0 ≤ c ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
    (a : Matrix α β (𝓞 K)), a ≠ 0 → ∀ {p q : ℕ}, 0 < p → p < q →
    Fintype.card β = q → Fintype.card α = p → ∀ {A : ℝ}, 0 ≤ A →
    (∀ k l, house ((a k l : 𝓞 K) : K) ≤ A) →
    ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
      ∀ l, house ((ξ l : 𝓞 K) : K) ≤ c * (c * q * A) ^ ((p : ℝ) / (q - p)) := by
  classical
  exact ⟨_, abs_nonneg _, by
    intro α β _ _ a ha p q hp hpq hβ hα A hA habs
    obtain ⟨ξ, h1, h2, h3⟩ := house.exists_ne_zero_int_vec_house_le K a ha hp hpq hβ habs hα
    exact ⟨ξ, h1, h2, fun l => (h3 l).trans (rpow_bound_abs _ _ _ _ (by positivity) hA)⟩⟩

/-- Bivariate polynomials over `K`; the outer variable plays the role of `Y`. -/
abbrev BiPoly (K : Type*) [Field K] := Polynomial (Polynomial K)

/-- The map `𝓞_K[X] → K[X]`. -/
abbrev toK (g : (𝓞 K)[X]) : K[X] := g.map (algebraMap (𝓞 K) K)

lemma house_coeff_le_of_pnorm {p : K[X]} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace K, pnorm w.1 p ≤ B) (k : ℕ) : house (p.coeff k) ≤ B :=
  house_le_of_places hB (fun w => (le_pnorm w.1 p k).trans (h w))

lemma pnorm_le_of_house {p : K[X]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, house (p.coeff k) ≤ B)
    (w : InfinitePlace K) : pnorm w.1 p ≤ B :=
  pnorm_le w.1 hB (fun k => (place_le_house w _).trans (h k))

/-- The auxiliary polynomial of equation (4). -/
theorem exists_aux_poly : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ (g : (𝓞 K)[X]) (d : 𝓞 K) (n t e : ℕ) (Hg Hd : ℝ),
    0 < n → n < (t + 1) * (e + 1) → g.natDegree < n → d ≠ 0 → 1 ≤ Hg → 1 ≤ Hd →
    (∀ i, house ((g.coeff i : 𝓞 K) : K) ≤ Hg) → house ((d : 𝓞 K) : K) ≤ Hd →
    ∃ P : BiPoly K, P ≠ 0 ∧ P.natDegree ≤ t ∧ (∀ j, (P.coeff j).natDegree ≤ e) ∧
      X ^ n ∣ P.eval (C ((d : K)⁻¹) * toK g) ∧
      (∀ i j, ∃ z : 𝓞 K, (P.coeff j).coeff i = z) ∧
      ∀ i j, house ((P.coeff j).coeff i) ≤
        Cs * (Cs * ((t + 1) * (e + 1) : ℕ) * (n * Hg * Hd) ^ t) ^
          ((n : ℝ) / (((t + 1) * (e + 1) : ℕ) - n)) := by
  classical
  obtain ⟨Cs, hc0, hsieg⟩ := siegel_const K
  refine ⟨Cs, hc0, fun g d n t e Hg Hd hn hnq hg hd hHg hHd hgH hdH => ?_⟩
  set q := (t + 1) * (e + 1) with hq
  set A : ℝ := (n * Hg * Hd) ^ t with hA
  have hA0 : 0 ≤ A := by positivity
  -- the linear system
  let a : Matrix (Fin n) (Fin (e + 1) × Fin (t + 1)) (𝓞 K) := fun k l =>
    (X ^ (l.1 : ℕ) * g ^ (l.2 : ℕ) * C (d ^ (t - l.2))).coeff k
  have ha : a ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨0, hn⟩) (0, 0)
    simp only [a, Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Matrix.zero_apply] at this
    rw [coeff_C_zero] at this
    exact pow_ne_zero t hd this
  have hcardβ : Fintype.card (Fin (e + 1) × Fin (t + 1)) = q := by
    simp [Fintype.card_prod, hq, mul_comm]
  -- bound on the entries
  have hentry : ∀ k l, house ((a k l : 𝓞 K) : K) ≤ A := by
    intro k l
    have hmap : ((a k l : 𝓞 K) : K) =
        (X ^ (l.1 : ℕ) * toK g ^ (l.2 : ℕ) * C ((d : K) ^ (t - l.2))).coeff k := by
      simp only [a, toK]
      rw [show (X ^ (l.1 : ℕ) * g.map (algebraMap (𝓞 K) K) ^ (l.2 : ℕ) *
          C ((d : K) ^ (t - l.2))) = (X ^ (l.1 : ℕ) * g ^ (l.2 : ℕ) * C (d ^ (t - l.2))).map
          (algebraMap (𝓞 K) K) by simp [Polynomial.map_mul, Polynomial.map_pow], coeff_map]
    rw [hmap]
    refine house_coeff_le_of_pnorm hA0 (fun w => ?_) k
    rw [mul_comm, pnorm_C_mul, pnorm_X_pow_mul]
    have hgdeg : (toK g).natDegree ≤ n - 1 :=
      (natDegree_map_le).trans (by omega)
    have hpow := pnorm_pow_le w.1 (toK g) hgdeg l.2
    have hcf : cf w.1 (n - 1 + 1) ≤ n := by
      refine (cf_le _ _).trans ?_
      rw [Nat.sub_add_cancel hn]; simp; exact_mod_cast hn
    have hgw : pnorm w.1 (toK g) ≤ Hg :=
      pnorm_le w.1 (by linarith) (fun i => by
        simp only [toK, coeff_map]
        exact (place_le_house w _).trans (hgH i))
    have hdw : w (d : K) ≤ Hd := (place_le_house w _).trans hdH
    have hl2 : (l.2 : ℕ) ≤ t := Nat.lt_succ_iff.mp l.2.2
    calc w ((d : K) ^ (t - l.2)) * pnorm w.1 (toK g ^ (l.2 : ℕ))
        ≤ Hd ^ (t - l.2) * ((n : ℝ) ^ (l.2 : ℕ) * Hg ^ (l.2 : ℕ)) := by
          rw [map_pow]
          refine mul_le_mul (pow_le_pow_left₀ (w.1.nonneg _) hdw _) (hpow.trans ?_)
            (pnorm_nonneg _ _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (cf_nonneg _ _) hcf _)
            (pow_le_pow_left₀ (pnorm_nonneg _ _) hgw _) (pow_nonneg (pnorm_nonneg _ _) _)
            (by positivity)
      _ ≤ Hd ^ t * ((n : ℝ) ^ t * Hg ^ t) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
          · exact Nat.sub_le _ _
      _ = A := by rw [hA, mul_pow, mul_pow]; ring
  obtain ⟨ξ, hξ0, hξa, hξb⟩ := hsieg a ha hn hnq hcardβ (by simp) hA0 hentry
  -- the polynomial
  let cξ : ℕ → ℕ → K := fun i j =>
    if h : i < e + 1 ∧ j < t + 1 then ((ξ (⟨i, h.1⟩, ⟨j, h.2⟩) : 𝓞 K) : K) else 0
  let P : BiPoly K := ∑ j ∈ Finset.range (t + 1),
    C (∑ i ∈ Finset.range (e + 1), C (cξ i j) * X ^ i) * X ^ j
  have hPcoeff : ∀ i j, (P.coeff j).coeff i = cξ i j := by
    intro i j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hi
      · rfl
      · simp only [cξ]; split
        · omega
        · simp
    · simp only [cξ]; split
      · omega
      · simp
  have hbound0 : 0 ≤ Cs * (Cs * ((t + 1) * (e + 1) : ℕ) * (n * Hg * Hd) ^ t) ^
      ((n : ℝ) / (((t + 1) * (e + 1) : ℕ) - n)) :=
    mul_nonneg hc0 (Real.rpow_nonneg (mul_nonneg (mul_nonneg hc0 (by positivity)) hA0) _)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonzero
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hξ0
    intro hP
    have h := hPcoeff l.1 l.2
    rw [hP] at h
    simp only [coeff_zero, cξ, l.1.2, l.2.2, and_self] at h
    apply hl
    have h' : ((ξ l : 𝓞 K) : K) = 0 := by simpa using h.symm
    exact_mod_cast h'
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext i
    rw [hPcoeff]
    simp only [cξ]; split
    · omega
    · simp
  · intro j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hPcoeff]
    simp only [cξ]; split
    · omega
    · simp
  · -- divisibility
    let QO : (𝓞 K)[X] := ∑ l : Fin (e + 1) × Fin (t + 1),
      C (ξ l) * (X ^ (l.1 : ℕ) * g ^ (l.2 : ℕ) * C (d ^ (t - l.2)))
    have hQO : X ^ n ∣ QO := by
      rw [X_pow_dvd_iff]
      intro k hk
      have := congrFun hξa ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [QO, finsetSum_coeff, coeff_C_mul]
      rw [← this]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [a]; ring
    have hQK : toK QO = C ((d : K) ^ t) * P.eval (C ((d : K)⁻¹) * toK g) := by
      have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
      have hL : toK QO = ∑ l : Fin (e + 1) × Fin (t + 1),
          C ((ξ l : 𝓞 K) : K) * (X ^ (l.1 : ℕ) * toK g ^ (l.2 : ℕ) * C ((d : K) ^ (t - l.2))) := by
        simp [QO, toK, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
      have hR : P.eval (C ((d : K)⁻¹) * toK g) = ∑ l : Fin (e + 1) × Fin (t + 1),
          C ((ξ l : 𝓞 K) : K) * X ^ (l.1 : ℕ) * (C ((d : K)⁻¹) * toK g) ^ (l.2 : ℕ) := by
        simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        rw [Finset.sum_range, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [cξ]; split
        · rfl
        · omega
      rw [hL, hR, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have hl2 : (l.2 : ℕ) ≤ t := Nat.lt_succ_iff.mp l.2.2
      have hpow : C ((d : K) ^ t) = C (d : K) ^ (t - l.2) * C (d : K) ^ (l.2 : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel hl2, C_pow]
      have huv : (C ((d : K)⁻¹)) ^ (l.2 : ℕ) * C (d : K) ^ (l.2 : ℕ) = 1 := by
        rw [← mul_pow, ← C_mul, inv_mul_cancel₀ hdK, C_1, one_pow]
      rw [hpow, show C ((d : K) ^ (t - (l.2 : ℕ))) = C (d : K) ^ (t - (l.2 : ℕ)) from C_pow,
        mul_pow]
      linear_combination -(C ((ξ l : 𝓞 K) : K) * X ^ (l.1 : ℕ) * toK g ^ (l.2 : ℕ) *
        C (d : K) ^ (t - l.2)) * huv
    have hdiv : X ^ n ∣ C ((d : K) ^ t) * P.eval (C ((d : K)⁻¹) * toK g) := by
      rw [← hQK]
      have := Polynomial.map_dvd (algebraMap (𝓞 K) K) hQO
      simpa [Polynomial.map_pow] using this
    have hunit : IsUnit (C ((d : K) ^ t)) :=
      isUnit_C.mpr (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)))
    exact (hunit.dvd_mul_left).mp hdiv
  · intro i j
    rw [hPcoeff]
    simp only [cξ]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by simp⟩
  · intro i j
    rw [hPcoeff]
    simp only [cξ]
    split_ifs with h
    · exact hξb (⟨i, h.1⟩, ⟨j, h.2⟩)
    · have h0 : house (0 : K) = 0 := by simp [house]
      rw [h0]
      exact mul_nonneg hc0 (Real.rpow_nonneg (mul_nonneg (mul_nonneg hc0 (by positivity)) hA0) _)

end Astra.Fourier
