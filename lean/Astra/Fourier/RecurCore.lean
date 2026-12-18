import Astra.Fourier.RecurBounds
import Astra.Fourier.CoreM2

/-!
# Section 2: local bounds for `Z_j`, `u_j` and the cell polynomial

With `A_m = round(ξ α^m)` and `ε_m = ξ α^m - A_m`:

* `u_j = -∑ F_k ε_{j+k}`, so `|u_j| ≤ H_F / 2`, and `u_j = 0` when `‖ξ α^{j+k}‖ < 1/H_F`
  for all `k ≤ d` (no deviation in `[j, j+d]`);
* finite places: `|Z_j|_v ≤ max(1,|a|_v)^d`;
* complex places `w ≠ w₀`: `|Z_j|_w ≤ H_F d max(1,|a|_w)^d` (the conjugated quotient vanishes);
* the real place `w₀`: `|Z_j - ξ α^j F'(α)| ≤ H_F d max(1,α)^d`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

lemma coeffSum_eq_range (F : ℤ[X]) :
    coeffSum F = ∑ k ∈ Finset.range (F.natDegree + 1), |(F.coeff k : ℝ)| := by
  unfold coeffSum
  exact F.sum_over_range (f := fun _ c => |(c : ℝ)|) (by simp)

lemma coeffSum_nonneg (F : ℤ[X]) : 0 ≤ coeffSum F := by
  rw [coeffSum_eq_range]; positivity

lemma coeffSum_pos {F : ℤ[X]} (hF : F ≠ 0) : 0 < coeffSum F := by
  rw [coeffSum_eq_range]
  have h : 0 < |(F.coeff F.natDegree : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]; exact leadingCoeff_ne_zero.mpr hF
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun k => |(F.coeff k : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ _))

/-! ### Rounding -/

/-- `A_m = round(ξ α^m)`. -/
def rnd (ξ α : ℝ) (m : ℕ) : ℤ := round (ξ * α ^ m)

/-- `ε_m = ξ α^m - A_m`. -/
def eps (ξ α : ℝ) (m : ℕ) : ℝ := ξ * α ^ m - round (ξ * α ^ m)

lemma rnd_eq (ξ α : ℝ) (m : ℕ) : (rnd ξ α m : ℝ) = ξ * α ^ m - eps ξ α m := by
  simp [rnd, eps]

lemma abs_eps_le (ξ α : ℝ) (m : ℕ) : |eps ξ α m| ≤ 1 / 2 := abs_sub_round _

lemma abs_eps_eq (ξ α : ℝ) (m : ℕ) : |eps ξ α m| = distZ (ξ * α ^ m) := rfl

lemma us_real (F : ℤ[X]) {ξ α : ℝ} (hF : aeval α F = 0) (j : ℕ) :
    (us F (rnd ξ α) j : ℝ) =
      -∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℝ) * eps ξ α (j + k) := by
  have h0 := aeval_eq_sum_range' F α
  rw [hF] at h0
  simp only [us, Int.cast_sum, Int.cast_mul, rnd_eq]
  have e : ∀ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℝ) * (ξ * α ^ (j + k) -
      eps ξ α (j + k)) = ξ * α ^ j * ((F.coeff k : ℝ) * α ^ k) -
        (F.coeff k : ℝ) * eps ξ α (j + k) := fun k _ => by rw [pow_add]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h0]
  ring

lemma abs_us_le (F : ℤ[X]) {ξ α : ℝ} (hF : aeval α F = 0) (j : ℕ) :
    |(us F (rnd ξ α) j : ℝ)| ≤ coeffSum F / 2 := by
  rw [us_real F hF, abs_neg, coeffSum_eq_range, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_eps_le _ _ _) (abs_nonneg _)

/-- No deviation in `[j, j + d]` forces `u_j = 0`. -/
lemma us_eq_zero (F : ℤ[X]) (hF0 : F ≠ 0) {ξ α : ℝ} (hF : aeval α F = 0) (j : ℕ)
    (h : ∀ k ≤ F.natDegree, distZ (ξ * α ^ (j + k)) < 1 / coeffSum F) :
    us F (rnd ξ α) j = 0 := by
  have hH := coeffSum_pos hF0
  have hlt : |(us F (rnd ξ α) j : ℝ)| < 1 := by
    rw [us_real F hF, abs_neg]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have hlt' : ∑ k ∈ Finset.range (F.natDegree + 1), |(F.coeff k : ℝ) * eps ξ α (j + k)| <
        ∑ k ∈ Finset.range (F.natDegree + 1), |(F.coeff k : ℝ)| * (1 / coeffSum F) := by
      refine Finset.sum_lt_sum (fun k hk => ?_) ⟨F.natDegree, Finset.self_mem_range_succ _, ?_⟩
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le (abs_nonneg _)
      · rw [abs_mul]
        have hc : 0 < |(F.coeff F.natDegree : ℝ)| := by
          rw [abs_pos, Int.cast_ne_zero]; exact leadingCoeff_ne_zero.mpr hF0
        exact mul_lt_mul_of_pos_left (h _ le_rfl) hc
    refine lt_of_lt_of_le hlt' (le_of_eq ?_)
    rw [← Finset.sum_mul, ← coeffSum_eq_range, mul_one_div_cancel hH.ne']
  have : |us F (rnd ξ α) j| < 1 := by exact_mod_cast hlt
  have h0 := abs_nonneg (us F (rnd ξ α) j)
  rw [← abs_eq_zero]; omega

/-! ### Place bounds -/

variable {K : Type*} [Field K] [NumberField K]

lemma finitePlace_intCast_le (v : FinitePlace K) (m : ℤ) : v (m : K) ≤ 1 := by
  show v.1 (m : K) ≤ 1
  exact (CoreData.finitePlace_nonarch v).apply_intCast_le_one (by simp) (by simp)
    (fun x => by simp)

lemma fin_Sk_le (v : FinitePlace K) (a : K) (A : ℕ → ℤ) (k j : ℕ) :
    v (Sk a A k j) ≤ max 1 (v a) ^ k := by
  induction k with
  | zero => simp [Sk]
  | succ k ih =>
    show v.1 (a * Sk a A k j + (A (j + k) : K)) ≤ _
    refine (CoreData.finitePlace_nonarch v _ _).trans (max_le ?_ ?_)
    · rw [map_mul, pow_succ']
      exact mul_le_mul (le_max_right _ _) ih (by exact v.1.nonneg _) (max_one_nonneg _)
    · exact (finitePlace_intCast_le v _).trans (one_le_pow₀ (le_max_left _ _))

lemma fin_Zs_le (v : FinitePlace K) (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (j : ℕ) :
    v (Zs a F A j) ≤ max 1 (v a) ^ F.natDegree := by
  show v.1 (∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : K) * Sk a A k j) ≤ _
  refine nonarch_sum_le (CoreData.finitePlace_nonarch v) _ _
    (pow_nonneg (max_one_nonneg _) _) (fun k hk => ?_)
  rw [map_mul]
  have hk : k ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc v.1 (F.coeff k : K) * v.1 (Sk a A k j) ≤ 1 * max 1 (v a) ^ k :=
        mul_le_mul (finitePlace_intCast_le v _) (fin_Sk_le v a A k j) (v.1.nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (le_max_left _ _) hk

lemma aeval_emb_eq_zero (φ : K →+* ℂ) {a : K} {F : ℤ[X]} (hF : aeval a F = 0) :
    aeval (φ a) F = 0 := by
  have h := aeval_eq_sum_range' F a
  rw [hF] at h
  rw [aeval_eq_sum_range']
  have := congrArg φ h
  simpa [map_sum] using this.symm

lemma aeval_real_complex {F : ℤ[X]} {α : ℝ} (hF : aeval α F = 0) : aeval (α : ℂ) F = 0 := by
  have h := aeval_eq_sum_range' F α
  rw [hF] at h
  rw [aeval_eq_sum_range']
  have := congrArg (fun r : ℝ => (r : ℂ)) h
  simpa using this.symm

/-- Places `w ≠ w₀`: the conjugated quotient vanishes at `α`. -/
lemma inf_Zs_le (w : InfinitePlace K) {a : K} {F : ℤ[X]} (hF : aeval a F = 0) {ξ α : ℝ}
    (hFα : aeval α F = 0) (hw : w.embedding a ≠ (α : ℂ)) (j : ℕ) :
    w (Zs a F (rnd ξ α) j) ≤ coeffSum F * (F.natDegree * max 1 (w a) ^ F.natDegree) := by
  rw [← InfinitePlace.norm_embedding_eq, emb_Zs w.embedding a F _ (rnd_eq ξ α) j,
    sum_Gc_eq_zero F hw (aeval_real_complex hFα) (aeval_emb_eq_zero _ hF), mul_zero, zero_sub,
    norm_neg]
  have := norm_sum_Ec_le F (w.embedding a) (abs_eps_le ξ α) j
  rwa [InfinitePlace.norm_embedding_eq] at this

/-- The real place: `Z_j ≈ ξ α^j F'(α)`. -/
lemma w0_Zs_sub (w0 : InfinitePlace K) {a : K} {F : ℤ[X]} {ξ α : ℝ} (hα0 : 0 ≤ α)
    (hα : w0.embedding a = (α : ℂ)) (j : ℕ) :
    ‖w0.embedding (Zs a F (rnd ξ α) j) - (ξ * α ^ j : ℂ) * aeval (α : ℂ) (derivative F)‖ ≤
      coeffSum F * (F.natDegree * max 1 α ^ F.natDegree) := by
  rw [emb_Zs w0.embedding a F _ (rnd_eq ξ α) j, hα, sum_Gc_self, sub_sub_cancel_left, norm_neg]
  have := norm_sum_Ec_le F (α : ℂ) (abs_eps_le ξ α) j
  rwa [Complex.norm_real, Real.norm_of_nonneg hα0] at this

lemma w0_Zs_le (w0 : InfinitePlace K) {a : K} {F : ℤ[X]} {ξ α : ℝ} (hξ : 0 ≤ ξ) (hα0 : 0 ≤ α)
    (hα : w0.embedding a = (α : ℂ)) (j : ℕ) :
    w0 (Zs a F (rnd ξ α) j) ≤ ξ * α ^ j * ‖aeval (α : ℂ) (derivative F)‖ +
      coeffSum F * (F.natDegree * max 1 α ^ F.natDegree) := by
  have h := w0_Zs_sub w0 (F := F) (ξ := ξ) hα0 hα j
  have h2 := norm_sub_norm_le (w0.embedding (Zs a F (rnd ξ α) j))
    ((ξ * α ^ j : ℂ) * aeval (α : ℂ) (derivative F))
  rw [InfinitePlace.norm_embedding_eq, norm_mul,
    show ((ξ : ℂ) * (α : ℂ) ^ j) = ((ξ * α ^ j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h2
  rw [show ((ξ : ℂ) * (α : ℂ) ^ j) = ((ξ * α ^ j : ℝ) : ℂ) by push_cast; ring] at h
  linarith

lemma w0_Zs_ge (w0 : InfinitePlace K) {a : K} {F : ℤ[X]} {ξ α : ℝ} (hξ : 0 ≤ ξ) (hα0 : 0 ≤ α)
    (hα : w0.embedding a = (α : ℂ)) (j : ℕ) :
    ξ * α ^ j * ‖aeval (α : ℂ) (derivative F)‖ -
      coeffSum F * (F.natDegree * max 1 α ^ F.natDegree) ≤ w0 (Zs a F (rnd ξ α) j) := by
  have h := w0_Zs_sub w0 (F := F) (ξ := ξ) hα0 hα j
  have h2 := norm_sub_norm_le ((ξ * α ^ j : ℂ) * aeval (α : ℂ) (derivative F))
    (w0.embedding (Zs a F (rnd ξ α) j))
  rw [InfinitePlace.norm_embedding_eq, norm_mul,
    show ((ξ : ℂ) * (α : ℂ) ^ j) = ((ξ * α ^ j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_sub_rev] at h2
  rw [show ((ξ : ℂ) * (α : ℂ) ^ j) = ((ξ * α ^ j : ℝ) : ℂ) by push_cast; ring] at h
  linarith

/-! ### Cell coefficients -/

lemma inf_intCast (w : InfinitePlace K) (m : ℤ) : w (m : K) = |(m : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

lemma inf_cellc_le (w : InfinitePlace K) (a : K) (F : ℤ[X]) (A : ℕ → ℤ) {U : ℝ}
    (hu : ∀ j, |(us F A j : ℝ)| ≤ U) (J G D i : ℕ) :
    w (cellc a F A J G D i) ≤ D * (max 1 (w a⁻¹) ^ D * U) := by
  unfold cellc
  refine (w.1.sum_le _ _).trans ?_
  have hB : ∀ s ∈ Finset.range D,
      w.1 (a⁻¹ ^ (s + 1) * (us F A (J + i * G + s) : K)) ≤ max 1 (w a⁻¹) ^ D * U := by
    intro s hs
    have hs' : s + 1 ≤ D := Finset.mem_range.mp hs
    rw [map_mul, map_pow]
    have h1 : w.1 (us F A (J + i * G + s) : K) ≤ U := by
      have := inf_intCast w (us F A (J + i * G + s)); exact this.le.trans (hu _)
    have h2 : w.1 a⁻¹ ^ (s + 1) ≤ max 1 (w a⁻¹) ^ D :=
      (pow_le_pow_left₀ (w.1.nonneg _) (le_max_right 1 (w a⁻¹)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hs')
    exact mul_le_mul h2 h1 (w.1.nonneg _) (pow_nonneg (max_one_nonneg _) _)
  refine (Finset.sum_le_sum hB).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma fin_cellc_le (v : FinitePlace K) (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (J G D i : ℕ) :
    v (cellc a F A J G D i) ≤ max 1 (v a⁻¹) ^ D := by
  show v.1 (∑ s ∈ Finset.range D, a⁻¹ ^ (s + 1) * (us F A (J + i * G + s) : K)) ≤ _
  refine nonarch_sum_le (CoreData.finitePlace_nonarch v) _ _
    (pow_nonneg (max_one_nonneg _) _) (fun s hs => ?_)
  have hs' : s + 1 ≤ D := Finset.mem_range.mp hs
  rw [map_mul, map_pow]
  have h2 : v.1 a⁻¹ ^ (s + 1) ≤ max 1 (v a⁻¹) ^ D :=
    (pow_le_pow_left₀ (v.1.nonneg _) (le_max_right 1 (v a⁻¹)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hs')
  calc v.1 a⁻¹ ^ (s + 1) * v.1 (us F A (J + i * G + s) : K) ≤ max 1 (v a⁻¹) ^ D * 1 :=
        mul_le_mul h2 (finitePlace_intCast_le v _) (v.1.nonneg _)
          (pow_nonneg (max_one_nonneg _) _)
    _ = _ := mul_one _

/-! ### Integrality: `b = a₀ a⁻¹` is an algebraic integer -/

lemma isIntegral_c0_mul_inv {a : K} (ha : a ≠ 0) {F : ℤ[X]} (hF : aeval a F = 0)
    (hc0 : F.coeff 0 ≠ 0) : IsIntegral ℤ ((F.coeff 0 : K) * a⁻¹) := by
  let := invertibleOfNonzero ha
  have h1 : aeval a⁻¹ F.reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (algebraMap ℤ K) a F).mpr (by rwa [aeval_def] at hF)
    rwa [invOf_eq_inv, ← aeval_def] at this
  have h2 := isIntegral_leadingCoeff_smul F.reverse a⁻¹ h1
  rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc0, zsmul_eq_mul] at h2

end Astra.Fourier
