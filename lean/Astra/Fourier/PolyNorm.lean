import Astra.Fourier.Places

/-!
# Coefficient norms of polynomials at an absolute value

`pnorm v p` is the largest `v`-size of a coefficient of `p : K[X]`; `bnorm v P` the same for
`P : K[X][Y]`.  The counting factor `cf v n` is `1` for nonarchimedean `v` and `n` otherwise,
so that `v (∑_{i ∈ s} f i) ≤ cf v #s · max v (f i)` uniformly.
-/

noncomputable section

open Polynomial Real

namespace Astra.Fourier

variable {K : Type*} [Field K]

/-- Counting factor: `1` at a nonarchimedean absolute value, `n` otherwise. -/
def cf (v : AbsoluteValue K ℝ) (n : ℕ) : ℝ :=
  open Classical in if IsNonarchimedean v then 1 else n

lemma cf_of_nonarch {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (n : ℕ) : cf v n = 1 := by
  simp [cf, hv]

lemma cf_le (v : AbsoluteValue K ℝ) (n : ℕ) : cf v n ≤ max 1 n := by
  unfold cf; split_ifs <;> simp

lemma one_le_cf (v : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cf v n := by
  unfold cf; split_ifs <;> simp [hn]

lemma cf_pos (v : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < cf v n :=
  lt_of_lt_of_le one_pos (one_le_cf v hn)

lemma cf_mono (v : AbsoluteValue K ℝ) {m n : ℕ} (h : m ≤ n) : cf v m ≤ cf v n := by
  unfold cf; split_ifs <;> simp [h]

lemma cf_mul (v : AbsoluteValue K ℝ) (m n : ℕ) : cf v (m * n) = cf v m * cf v n := by
  unfold cf; split_ifs <;> simp

lemma cf_nonneg (v : AbsoluteValue K ℝ) (n : ℕ) : 0 ≤ cf v n := by
  unfold cf; split_ifs <;> simp

lemma nonarch_sum_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {ι : Type*}
    (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hv _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The uniform sum bound. -/
lemma abv_sum_le_cf (v : AbsoluteValue K ℝ) {ι : Type*} (s : Finset ι) (f : ι → K) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ cf v s.card * B := by
  unfold cf
  split_ifs with hv
  · rw [one_mul]; exact nonarch_sum_le hv s f hB h
  · refine (v.sum_le s f).trans ?_
    calc ∑ i ∈ s, v (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma abv_sum_le_cf' (v : AbsoluteValue K ℝ) {ι : Type*} (s : Finset ι) (f : ι → K) {B : ℝ}
    {N : ℕ} (hN : s.card ≤ N) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ cf v N * B :=
  (abv_sum_le_cf v s f hB h).trans (mul_le_mul_of_nonneg_right (cf_mono v hN) hB)

/-! ### Univariate coefficient norm -/

/-- The largest `v`-size of a coefficient. -/
def pnormNN (v : AbsoluteValue K ℝ) (p : K[X]) : NNReal :=
  p.support.sup fun i => (⟨v (p.coeff i), v.nonneg _⟩ : NNReal)

/-- The largest `v`-size of a coefficient, as a real number. -/
def pnorm (v : AbsoluteValue K ℝ) (p : K[X]) : ℝ := (pnormNN v p : ℝ)

variable (v : AbsoluteValue K ℝ)

lemma pnorm_nonneg (p : K[X]) : 0 ≤ pnorm v p := NNReal.coe_nonneg _

lemma le_pnorm (p : K[X]) (i : ℕ) : v (p.coeff i) ≤ pnorm v p := by
  by_cases hi : i ∈ p.support
  · have := Finset.le_sup (f := fun i => (⟨v (p.coeff i), v.nonneg _⟩ : NNReal)) hi
    exact NNReal.coe_le_coe.mpr this
  · rw [notMem_support_iff.mp hi, map_zero]; exact pnorm_nonneg v p

lemma pnorm_le {p : K[X]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, v (p.coeff i) ≤ B) :
    pnorm v p ≤ B := by
  have : pnormNN v p ≤ ⟨B, hB⟩ :=
    Finset.sup_le (fun i _ => NNReal.coe_le_coe.mp (h i))
  exact NNReal.coe_le_coe.mpr this

lemma pnorm_zero : pnorm v (0 : K[X]) = 0 :=
  le_antisymm (pnorm_le v le_rfl (fun i => by simp)) (pnorm_nonneg v _)

lemma pnorm_C (c : K) : pnorm v (C c) = v c := by
  refine le_antisymm (pnorm_le v (v.nonneg c) (fun i => ?_)) ?_
  · rw [coeff_C]; split_ifs <;> simp [v.nonneg]
  · simpa using le_pnorm v (C c) 0

/-- Evaluation bound. -/
lemma abv_eval_le (p : K[X]) {d : ℕ} (hd : p.natDegree ≤ d) (x : K) :
    v (p.eval x) ≤ cf v (d + 1) * (pnorm v p * max 1 (v x) ^ d) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  have hB : 0 ≤ pnorm v p * max 1 (v x) ^ d :=
    mul_nonneg (pnorm_nonneg v p) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  refine (abv_sum_le_cf v _ _ hB (fun i hi => ?_)).trans (by simp)
  rw [map_mul, map_pow]
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine mul_le_mul (le_pnorm v p i) ?_ (pow_nonneg (v.nonneg x) _) (pnorm_nonneg v p)
  calc v x ^ i ≤ max 1 (v x) ^ i := pow_le_pow_left₀ (v.nonneg x) (le_max_right _ _) i
    _ ≤ max 1 (v x) ^ d := pow_le_pow_right₀ (le_max_left _ _) hi'

/-- Product bound. -/
lemma pnorm_mul_le (p q : K[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    pnorm v (p * q) ≤ cf v (d + 1) * (pnorm v p * pnorm v q) := by
  have hB : 0 ≤ pnorm v p * pnorm v q := mul_nonneg (pnorm_nonneg v p) (pnorm_nonneg v q)
  refine pnorm_le v (mul_nonneg (cf_nonneg v _) hB) (fun k => ?_)
  rw [coeff_mul]
  -- only terms with `i ≤ d` survive
  have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, p.coeff x.1 * q.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x => x.1 ≤ d),
        p.coeff x.1 * q.coeff x.2 := by
    rw [Finset.sum_filter_of_ne]
    intro x _ hx
    by_contra h
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (not_le.mp h)), zero_mul])
  rw [hsplit]
  refine abv_sum_le_cf' v _ _ ?_ hB (fun x _ => ?_)
  · have : (Finset.HasAntidiagonal.antidiagonal k).filter (fun x => x.1 ≤ d) ⊆
        (Finset.range (d + 1)).image (fun i => (i, k - i)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨x.1, by omega, by ext <;> simp; omega⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  · rw [map_mul]
    exact mul_le_mul (le_pnorm v p _) (le_pnorm v q _) (v.nonneg _) (pnorm_nonneg v p)

lemma pnorm_add_le (p q : K[X]) : pnorm v (p + q) ≤ cf v 2 * max (pnorm v p) (pnorm v q) := by
  refine pnorm_le v (mul_nonneg (cf_nonneg v _) (le_trans (pnorm_nonneg v p) (le_max_left _ _)))
    (fun i => ?_)
  rw [coeff_add]
  have := abv_sum_le_cf v (Finset.univ : Finset (Fin 2)) ![p.coeff i, q.coeff i]
    (le_trans (pnorm_nonneg v p) (le_max_left _ _)) (by
      intro j _
      fin_cases j
      · exact (le_pnorm v p i).trans (le_max_left (pnorm v p) (pnorm v q))
      · exact (le_pnorm v q i).trans (le_max_right (pnorm v p) (pnorm v q)))
  simpa [Fin.sum_univ_two] using this

lemma pnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → K[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, pnorm v (f i) ≤ B) : pnorm v (∑ i ∈ s, f i) ≤ cf v s.card * B := by
  refine pnorm_le v (mul_nonneg (cf_nonneg v _) hB) (fun k => ?_)
  rw [finsetSum_coeff]
  exact abv_sum_le_cf v s _ hB (fun i hi => (le_pnorm v _ k).trans (h i hi))

lemma pnorm_C_mul (c : K) (p : K[X]) : pnorm v (C c * p) = v c * pnorm v p := by
  refine le_antisymm (pnorm_le v (mul_nonneg (v.nonneg c) (pnorm_nonneg v p)) (fun i => ?_)) ?_
  · rw [coeff_C_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_pnorm v p i) (v.nonneg c)
  · by_cases hc : c = 0
    · simp [hc, pnorm_nonneg]
    have hvc : 0 < v c := v.pos hc
    rw [← le_div_iff₀' hvc]
    refine pnorm_le v (div_nonneg (pnorm_nonneg v _) hvc.le) (fun i => ?_)
    rw [le_div_iff₀' hvc, ← map_mul, ← coeff_C_mul]
    exact le_pnorm v _ i

lemma pnorm_X_pow_mul (k : ℕ) (p : K[X]) : pnorm v (X ^ k * p) = pnorm v p := by
  refine le_antisymm (pnorm_le v (pnorm_nonneg v p) (fun i => ?_))
    (pnorm_le v (pnorm_nonneg v _) (fun i => ?_))
  · rw [coeff_X_pow_mul']
    split_ifs
    · exact le_pnorm v p _
    · simp [pnorm_nonneg]
  · rw [← coeff_X_pow_mul p k i, mul_comm]; exact le_pnorm v _ _

/-- Powers: `pnorm (p^j) ≤ cf(d+1)^j · pnorm(p)^j` with `d ≥ natDegree p`. -/
lemma pnorm_pow_le (p : K[X]) {d : ℕ} (hd : p.natDegree ≤ d) (j : ℕ) :
    pnorm v (p ^ j) ≤ cf v (d + 1) ^ j * pnorm v p ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [← C_1, pnorm_C, map_one]
  | succ j ih =>
    rw [pow_succ, mul_comm (p ^ j) p]
    refine (pnorm_mul_le v p (p ^ j) hd).trans ?_
    rw [pow_succ, pow_succ]
    have h0 := cf_nonneg v (d + 1)
    calc cf v (d + 1) * (pnorm v p * pnorm v (p ^ j))
        ≤ cf v (d + 1) * (pnorm v p * (cf v (d + 1) ^ j * pnorm v p ^ j)) := by
          gcongr; exact pnorm_nonneg v p
      _ = cf v (d + 1) ^ j * cf v (d + 1) * (pnorm v p ^ j * pnorm v p) := by ring

end Astra.Fourier
