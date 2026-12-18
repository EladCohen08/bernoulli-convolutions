import Astra.Fourier.CoreMain

/-!
# Section 2: the projected recurrence (shift `η = 0`)

For `a ∈ K` a root of `F ∈ ℤ[X]` and an integer sequence `A`, put
`S_0 = 0`, `S_{k+1}(j) = a S_k(j) + A_{j+k}` (so `S_k(j) = ∑_{i<k} a^{k-1-i} A_{j+i}`),
`Z_j = ∑_k F_k S_k(j)` and `u_j = ∑_k F_k A_{j+k} ∈ ℤ`.  Then `Z_{j+1} = a Z_j + u_j`
(this is `Z_j = (F(X)/(X-a))(S) A_j` without dividing polynomials).

Telescoping over `n` cells of length `G` starting at `J`, with all `u` vanishing outside the
first `D` slots of each cell, gives the central identity (3):
`f(x) - y = x^n z` with `x = a^{-G}`, `y = -Z_J`, `z = Z_{J+nG}`,
`f = ∑_{i<n} c_i X^i`, `c_i = ∑_{s<D} a^{-1-s} u_{J+iG+s}`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K]

/-- `S_k(j) = ∑_{i<k} a^{k-1-i} A_{j+i}`, recursively. -/
def Sk (a : K) (A : ℕ → ℤ) : ℕ → ℕ → K
  | 0, _ => 0
  | k + 1, j => a * Sk a A k j + (A (j + k) : K)

/-- `Z_j`. -/
def Zs (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (j : ℕ) : K :=
  ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : K) * Sk a A k j

/-- `u_j = (F(S) A)_j`. -/
def us (F : ℤ[X]) (A : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * A (j + k)

lemma Sk_succ_right (a : K) (A : ℕ → ℤ) (k j : ℕ) :
    Sk a A k (j + 1) = a * Sk a A k j + (A (j + k) : K) - a ^ k * (A j : K) := by
  induction k with
  | zero => simp [Sk]
  | succ k ih =>
    simp only [Sk]
    rw [ih, show j + 1 + k = j + (k + 1) by ring]
    ring

lemma aeval_eq_sum_range' (F : ℤ[X]) (a : K) :
    aeval a F = ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : K) * a ^ k := by
  rw [aeval_eq_sum_range]; simp [zsmul_eq_mul]

/-- The recurrence `Z_{j+1} = a Z_j + u_j`. -/
lemma Zs_succ {a : K} {F : ℤ[X]} (hF : aeval a F = 0) (A : ℕ → ℤ) (j : ℕ) :
    Zs a F A (j + 1) = a * Zs a F A j + (us F A j : K) := by
  have h0 := aeval_eq_sum_range' F a
  rw [hF] at h0
  simp only [Zs, us, Sk_succ_right, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  have : ∀ k ∈ Finset.range (F.natDegree + 1),
      (F.coeff k : K) * (a * Sk a A k j + (A (j + k) : K) - a ^ k * (A j : K)) =
      a * ((F.coeff k : K) * Sk a A k j) + (F.coeff k : K) * (A (j + k) : K) -
        (A j : K) * ((F.coeff k : K) * a ^ k) := fun k _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.range (F.natDegree + 1), (A j : K) * ((F.coeff x : K) * a ^ x) = 0 := by
    rw [← Finset.mul_sum, ← h0, mul_zero]
  rw [h1, sub_zero]

/-- Telescoping. -/
lemma Zs_tele {a : K} (ha : a ≠ 0) {F : ℤ[X]} (hF : aeval a F = 0) (A : ℕ → ℤ) (J k : ℕ) :
    a⁻¹ ^ k * Zs a F A (J + k) =
      Zs a F A J + ∑ t ∈ Finset.range k, a⁻¹ ^ (t + 1) * (us F A (J + t) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show J + (k + 1) = J + k + 1 by ring, ← add_assoc, ← ih,
      Zs_succ hF, pow_succ]
    field_simp

/-- The cell coefficients. -/
def cellc (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (J G D i : ℕ) : K :=
  ∑ s ∈ Finset.range D, a⁻¹ ^ (s + 1) * (us F A (J + i * G + s) : K)

/-- The cell polynomial `f`. -/
def cellf (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (J G D n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range n, Polynomial.C (cellc a F A J G D i) * X ^ i

lemma sum_cells (a : K) (F : ℤ[X]) (A : ℕ → ℤ) {J G D : ℕ} (hDG : D ≤ G)
    (n : ℕ) (hcell : ∀ i < n, ∀ s, D ≤ s → s < G → us F A (J + i * G + s) = 0) :
    ∑ t ∈ Finset.range (n * G), a⁻¹ ^ (t + 1) * (us F A (J + t) : K) =
      ∑ i ∈ Finset.range n, (a⁻¹ ^ G) ^ i * cellc a F A J G D i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (fun i hi => hcell i (by omega)), show (n + 1) * G = n * G + G by ring, Finset.sum_range_add]
    congr 1
    obtain ⟨E, rfl⟩ : ∃ E, G = D + E := ⟨G - D, by omega⟩
    rw [Finset.sum_range_add, cellc, Finset.mul_sum]
    have hz : ∑ x ∈ Finset.range E, a⁻¹ ^ (n * (D + E) + (D + x) + 1) *
        (us F A (J + (n * (D + E) + (D + x))) : K) = 0 := by
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have := hcell n (by omega) (D + s) (by omega) (by have := Finset.mem_range.mp hs; omega)
      rw [show J + (n * (D + E) + (D + s)) = J + n * (D + E) + (D + s) by ring, this]
      simp
    rw [hz, add_zero]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [show J + (n * (D + E) + s) = J + n * (D + E) + s by ring, ← pow_mul,
      show n * (D + E) + s + 1 = (D + E) * n + (s + 1) by ring, pow_add]
    ring

/-- **The central identity (3)**: `f(x) - y = x^n z`. -/
theorem central_identity {a : K} (ha : a ≠ 0) {F : ℤ[X]} (hF : aeval a F = 0) (A : ℕ → ℤ)
    {J G D n : ℕ} (hDG : D ≤ G)
    (hcell : ∀ i < n, ∀ s, D ≤ s → s < G → us F A (J + i * G + s) = 0) :
    (cellf a F A J G D n).eval (a⁻¹ ^ G) - (-Zs a F A J) =
      (a⁻¹ ^ G) ^ n * Zs a F A (J + n * G) := by
  have h := Zs_tele ha hF A J (n * G)
  have e : a⁻¹ ^ (n * G) = (a⁻¹ ^ G) ^ n := by rw [← pow_mul, mul_comm]
  rw [sum_cells a F A hDG n hcell, e] at h
  rw [h, cellf, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [sub_neg_eq_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma natDegree_cellf (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (J G D : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (cellf a F A J G D n).natDegree < n := by
  rw [cellf]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) (fun i hi => ?_))
    (by omega)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]; have := Finset.mem_range.mp hi; omega

lemma coeff_cellf (a : K) (F : ℤ[X]) (A : ℕ → ℤ) (J G D n k : ℕ) :
    (cellf a F A J G D n).coeff k = if k < n then cellc a F A J G D k else 0 := by
  rw [cellf, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · refine Finset.sum_eq_zero (fun i hi => ?_)
    have : k ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [this]

end Astra.Fourier
