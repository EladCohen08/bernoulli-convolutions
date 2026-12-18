import Astra.Fourier.Recur
import Astra.Fourier.Defs

/-!
# Section 2: local bounds for the recurrence

* finite places: `|S_k(j)|_v ≤ max(1,|a|_v)^k`, hence `|Z_j|_v ≤ max(1,|a|_v)^d`;
* complex embeddings `φ` with `β = φ(a)`, `A_m = ξ α^m - ε_m`:
  `φ(S_k(j)) = ξ α^j G_k(β) - E_k(j)` with `(α - β) G_k = α^k - β^k`, `|E_k| ≤ k max(1,|β|)^k`.
  Since `F(α) = F(β) = 0`, `∑ F_k G_k = 0` when `β ≠ α` (Section 2: "the conjugated quotient
  vanishes at α"), while `∑ F_k G_k(α) = F'(α)` at the real place.
* `u_j = -∑ F_k ε_{j+k}`: bounded by `H_F/2`, and zero when no deviation occurs in `[j, j+d]`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

/-! ### Complex bookkeeping -/

/-- `G_k(β) = ∑_{i<k} β^{k-1-i} α^i`. -/
def Gc (β α : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => β * Gc β α k + α ^ k

/-- `E_k(j) = ∑_{i<k} β^{k-1-i} ε_{j+i}`. -/
def Ec (β : ℂ) (ε : ℕ → ℝ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | k + 1, j => β * Ec β ε k j + (ε (j + k) : ℂ)

lemma sub_mul_Gc (β α : ℂ) (k : ℕ) : (α - β) * Gc β α k = α ^ k - β ^ k := by
  induction k with
  | zero => simp [Gc]
  | succ k ih => simp only [Gc]; rw [pow_succ, pow_succ]; linear_combination β * ih

lemma Gc_self (α : ℂ) (k : ℕ) : Gc α α k = k * α ^ (k - 1) := by
  induction k with
  | zero => simp [Gc]
  | succ k ih =>
    simp only [Gc, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring

lemma norm_Ec_le (β : ℂ) {ε : ℕ → ℝ} (hε : ∀ m, |ε m| ≤ 1 / 2) (k j : ℕ) :
    ‖Ec β ε k j‖ ≤ k * max 1 ‖β‖ ^ k := by
  induction k with
  | zero => simp [Ec]
  | succ k ih =>
    simp only [Ec]
    set M := max 1 ‖β‖
    have hM : 1 ≤ M := le_max_left _ _
    have hβ : ‖β‖ ≤ M := le_max_right _ _
    have h1 : ‖(ε (j + k) : ℂ)‖ ≤ M ^ (k + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hε _).trans (by have := one_le_pow₀ (n := k + 1) hM; linarith)
    have hMk : 0 ≤ M ^ k := by positivity
    calc ‖β * Ec β ε k j + (ε (j + k) : ℂ)‖ ≤ ‖β‖ * ‖Ec β ε k j‖ + ‖(ε (j + k) : ℂ)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ M * (k * M ^ k) + M ^ (k + 1) := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) := by push_cast; ring

variable {K : Type*} [Field K]

lemma emb_Sk (φ : K →+* ℂ) (a : K) (A : ℕ → ℤ) {α ξ : ℝ} {ε : ℕ → ℝ}
    (hA : ∀ m, (A m : ℝ) = ξ * α ^ m - ε m) (k j : ℕ) :
    φ (Sk a A k j) = (ξ * α ^ j : ℂ) * Gc (φ a) α k - Ec (φ a) ε k j := by
  induction k with
  | zero => simp [Sk, Gc, Ec]
  | succ k ih =>
    simp only [Sk, Gc, Ec, map_add, map_mul, map_intCast, ih]
    have : ((A (j + k) : ℤ) : ℂ) = ((ξ * α ^ (j + k) - ε (j + k) : ℝ) : ℂ) := by
      rw [← hA]; simp
    rw [this]; push_cast; ring

lemma emb_Zs (φ : K →+* ℂ) (a : K) (F : ℤ[X]) (A : ℕ → ℤ) {α ξ : ℝ} {ε : ℕ → ℝ}
    (hA : ∀ m, (A m : ℝ) = ξ * α ^ m - ε m) (j : ℕ) :
    φ (Zs a F A j) = (ξ * α ^ j : ℂ) *
        ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Gc (φ a) α k -
      ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Ec (φ a) ε k j := by
  simp only [Zs, map_sum, map_mul, map_intCast, emb_Sk φ a A hA, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

lemma sum_Gc_eq_zero (F : ℤ[X]) {α β : ℂ} (hβ : β ≠ α) (hα : aeval α F = 0)
    (hb : aeval β F = 0) :
    ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Gc β α k = 0 := by
  have h1 := aeval_eq_sum_range' F α
  have h2 := aeval_eq_sum_range' F β
  rw [hα] at h1; rw [hb] at h2
  have hne : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have : (α - β) * ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Gc β α k = 0 := by
    rw [Finset.mul_sum]
    have e : ∀ k ∈ Finset.range (F.natDegree + 1),
        (α - β) * ((F.coeff k : ℂ) * Gc β α k) = (F.coeff k : ℂ) * α ^ k - (F.coeff k : ℂ) * β ^ k :=
      fun k _ => by rw [mul_left_comm, sub_mul_Gc]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← h1, ← h2, sub_zero]
  exact (mul_eq_zero.mp this).resolve_left hne

lemma sum_Gc_self (F : ℤ[X]) (α : ℂ) :
    ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Gc α α k =
      aeval α (derivative F) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [aeval_def, eval₂_eq_eval_map, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl,
    ← derivative_map, derivative_eval, Polynomial.sum_over_range _ (by simp),
    natDegree_map_eq_of_injective hinj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Gc_self, coeff_map]
  simp only [eq_intCast]
  ring

/-- The bound for `E`-sums. -/
lemma norm_sum_Ec_le (F : ℤ[X]) (β : ℂ) {ε : ℕ → ℝ} (hε : ∀ m, |ε m| ≤ 1 / 2) (j : ℕ) :
    ‖∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k : ℂ) * Ec β ε k j‖ ≤
      coeffSum F * (F.natDegree * max 1 ‖β‖ ^ F.natDegree) := by
  have hcs : coeffSum F = ∑ k ∈ Finset.range (F.natDegree + 1), |(F.coeff k : ℝ)| := by
    unfold coeffSum
    exact (F.sum_over_range (f := fun _ c => |(c : ℝ)|) (by simp))
  rw [hcs, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
  rw [norm_mul]
  have hk : k ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ‖(F.coeff k : ℂ)‖ = |(F.coeff k : ℝ)| := by
    rw [← Complex.norm_intCast]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((norm_Ec_le β hε k j).trans ?_) (abs_nonneg _)
  have hM : 1 ≤ max 1 ‖β‖ := le_max_left _ _
  exact mul_le_mul (by exact_mod_cast hk) (pow_le_pow_right₀ hM hk) (by positivity)
    (Nat.cast_nonneg _)

end Astra.Fourier
