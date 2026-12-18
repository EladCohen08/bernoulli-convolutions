import Astra.Fourier.Window3

/-!
# Section 8: geometric windows ⇒ `ArithGeneric` (case `M > α²`)

Windows `[s_k, s_k + L_k + d)` with `L_k = L₁ λ^k`, `L₁ = ⌊√N⌋`, `k ≤ log_λ (N / 3L₁)`, are
disjoint subsets of `[1, N]`; each holds `≥ c log L₁ ≥ (c/4) log N` deviations, and there are
`≥ log N / (4 log λ)` of them.  A same-parity subset of the union is `1`-separated and has
at least half the elements.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

/-- Same-parity elements are `1`-separated; one parity class has half the elements. -/
lemma exists_separated_half (T : Finset ℕ) :
    ∃ S ⊆ T, Separated 1 S ∧ (T.card : ℝ) ≤ 2 * S.card := by
  have hsep : ∀ b : ℕ, Separated 1 (T.filter (fun i => i % 2 = b)) := by
    intro b i hi j hj hij
    rw [Finset.mem_filter] at hi hj
    omega
  have hc := Finset.card_filter_add_card_filter_not (s := T) (fun i => i % 2 = 0)
  have hneg : T.filter (fun i => ¬ i % 2 = 0) = T.filter (fun i => i % 2 = 1) := by
    exact Finset.filter_congr (fun i _ => by omega)
  rw [hneg] at hc
  by_cases h : (T.filter (fun i => i % 2 = 1)).card ≤ (T.filter (fun i => i % 2 = 0)).card
  · refine ⟨_, Finset.filter_subset _ _, hsep 0, ?_⟩
    have : T.card ≤ 2 * (T.filter (fun i => i % 2 = 0)).card := by omega
    exact_mod_cast this
  · refine ⟨_, Finset.filter_subset _ _, hsep 1, ?_⟩
    have : T.card ≤ 2 * (T.filter (fun i => i % 2 = 1)).card := by omega
    exact_mod_cast this

variable {K : Type*} [Field K] [NumberField K]

namespace RealSetup

variable (S : RealSetup K)

lemma log_1296 : log (1296 : ℝ) = 2 * log 4 + 4 * log 3 := by
  rw [show (1296 : ℝ) = 4 ^ 2 * 3 ^ 4 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, log_pow]
  push_cast; ring

/-- Real bookkeeping for the number of windows. -/
lemma count_arith {c lN lL lx ll K1 : ℝ} (hc : 0 < c) (hll : 0 < ll)
    (hN : 2 * log 4 + 4 * log 3 ≤ lN) (hL : lN < log 4 + 2 * lL) (hx : lL - log 3 < lx)
    (hK : lx ≤ K1 * ll) :
    c / (16 * ll) * lN ^ 2 ≤ K1 * (c * lL) := by
  have h3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have h4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hlL : lN / 4 ≤ lL := by linarith
  have hlx : lN / 4 ≤ lx := by linarith
  have hN0 : 0 ≤ lN := by linarith
  have hK1 : lN / (4 * ll) ≤ K1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hK10 : 0 ≤ K1 := le_trans (by positivity) hK1
  calc c / (16 * ll) * lN ^ 2 = (lN / (4 * ll)) * (c * (lN / 4)) := by field_simp; ring
    _ ≤ K1 * (c * lL) := by
      apply mul_le_mul hK1 (mul_le_mul_of_nonneg_left hlL hc.le) (by positivity) hK10

/-- **Equation (1)** (`η = 0`, `R = 1`) when `M > α²`, from the window count. -/
theorem arithGeneric (hM2 : 2 * log S.α < logM S.a) : ArithGeneric S.α S.F := by
  obtain ⟨c, hc, ρ1, hρ1, hρ11, L0, HW⟩ := S.window_count hM2
  set lam : ℕ := ⌈8 / ρ1⌉₊ + 1 with hlam
  have hlamr : (8 : ℝ) + ρ1 ≤ lam * ρ1 := by
    have := Nat.le_ceil (8 / ρ1)
    rw [div_le_iff₀ hρ1] at this
    rw [hlam]; push_cast; nlinarith
  have hlam2 : 2 ≤ lam := by
    have : (2 : ℝ) ≤ lam := by nlinarith
    exact_mod_cast this
  have hll : 0 < log (lam : ℝ) := log_pos (by exact_mod_cast (show 1 < lam by omega))
  set B : ℕ := L0 + S.d + ⌈4 / ρ1⌉₊ + 12 with hB
  refine ⟨c / (32 * log lam), by positivity, B ^ 2 + 1296, fun N hN ξ hξ => ?_⟩
  obtain ⟨hξ1, hξα⟩ := hξ
  set L1 := Nat.sqrt N with hL1
  have hBL : B ≤ L1 := Nat.le_sqrt'.mpr (by omega)
  have hL1sq : L1 ^ 2 ≤ N := Nat.sqrt_le' N
  have hL1lt : N < (L1 + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h3L : 3 * L1 ≤ N := by nlinarith
  set x := N / (3 * L1) with hx
  have hx0 : x ≠ 0 := (Nat.div_pos h3L (by omega)).ne'
  have hxN : x * (3 * L1) ≤ N := Nat.div_mul_le_self N (3 * L1)
  have hxlt : N < (x + 1) * (3 * L1) := by
    have h1 := Nat.div_add_mod N (3 * L1)
    have h2 := Nat.mod_lt N (show 0 < 3 * L1 by omega)
    rw [← hx] at h1; nlinarith
  set Kc := Nat.log lam x with hKc
  have hKx : lam ^ Kc ≤ x := Nat.pow_log_le_self lam hx0
  have hxK : x < lam ^ (Kc + 1) := Nat.lt_pow_succ_log_self (by omega) x
  -- windows
  set Lk : ℕ → ℕ := fun k => L1 * lam ^ k with hLk
  set sk : ℕ → ℕ := fun k => ⌊ρ1 * (Lk k : ℝ) / 4⌋₊ with hsk
  set W : ℕ → Finset ℕ := fun k => S.winDev ξ (sk k) (Lk k) with hW
  have hLk1 : ∀ k, L1 ≤ Lk k := fun k => Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hLkN : ∀ k ≤ Kc, 3 * Lk k ≤ N := by
    intro k hk
    have : lam ^ k ≤ x := (Nat.pow_le_pow_right (by omega) hk).trans hKx
    have : L1 * lam ^ k ≤ L1 * x := Nat.mul_le_mul_left _ this
    simp only [hLk]; nlinarith
  have hskL : ∀ k, sk k ≤ Lk k := by
    intro k
    have : (sk k : ℝ) ≤ Lk k := by
      have h1 : (sk k : ℝ) ≤ ρ1 * (Lk k : ℝ) / 4 := Nat.floor_le (by positivity)
      have : (0 : ℝ) ≤ Lk k := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  have hd1 : S.d + 1 ≤ L1 := by omega
  have hstep : ∀ k, sk k + Lk k + S.d ≤ sk (k + 1) := by
    intro k
    have hL : (Lk (k + 1) : ℝ) = lam * Lk k := by simp only [hLk]; push_cast; ring
    have h1 : (sk k : ℝ) ≤ ρ1 * (Lk k : ℝ) / 4 := Nat.floor_le (by positivity)
    have h2 : ρ1 * (Lk (k + 1) : ℝ) / 4 < sk (k + 1) + 1 := Nat.lt_floor_add_one _
    have h3 : ((S.d + 1 : ℕ) : ℝ) ≤ Lk k := by exact_mod_cast hd1.trans (hLk1 k)
    push_cast at h3
    have h4 : (0 : ℝ) ≤ Lk k := Nat.cast_nonneg _
    have : (sk k : ℝ) + Lk k + S.d < sk (k + 1) + 1 := by
      rw [hL] at h2
      nlinarith
    have : sk k + Lk k + S.d < sk (k + 1) + 1 := by exact_mod_cast this
    omega
  have hmono : Monotone sk := monotone_nat_of_le_succ (fun k => by have := hstep k; omega)
  -- disjointness
  have hdisj : ((Finset.range (Kc + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    have key : ∀ a b, a < b → Disjoint (W a) (W b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro t ha hb
      simp only [hW, winDev, Finset.mem_filter, Finset.mem_Ico] at ha hb
      have := hstep a
      have := hmono (show a + 1 ≤ b by omega)
      omega
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  set U := (Finset.range (Kc + 1)).biUnion W with hU
  -- `U` lies in the deviation set
  have hsk1 : 1 ≤ sk 0 := by
    simp only [hsk]
    apply Nat.le_floor
    have h1 := Nat.le_ceil (4 / ρ1)
    have h2 : ((⌈4 / ρ1⌉₊ : ℕ) : ℝ) ≤ Lk 0 := by
      exact_mod_cast (show ⌈4 / ρ1⌉₊ ≤ Lk 0 by have := hLk1 0; omega)
    rw [div_le_iff₀ hρ1] at h1
    push_cast; nlinarith
  have hUsub : U ⊆ devSet S.α ξ (1 / coeffSum S.F) N := by
    intro t ht
    rw [hU, Finset.mem_biUnion] at ht
    obtain ⟨k, hk, htk⟩ := ht
    have hk' : k ≤ Kc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hW, winDev, Finset.mem_filter, Finset.mem_Ico] at htk
    rw [devSet, Finset.mem_filter, Finset.mem_Icc]
    have h1 := hmono (Nat.zero_le k)
    have h2 := hLkN k hk'
    have h3 := hskL k
    refine ⟨⟨by omega, by omega⟩, htk.2⟩
  -- counting
  have hcard : U.card = ∑ k ∈ Finset.range (Kc + 1), (W k).card := Finset.card_biUnion hdisj
  have hL1r : (1 : ℝ) ≤ L1 := by exact_mod_cast (show 1 ≤ L1 by omega)
  have hWk : ∀ k ∈ Finset.range (Kc + 1), c * log L1 ≤ ((W k).card : ℝ) := by
    intro k _
    have h := HW (Lk k) (by have := hLk1 k; omega) ξ hξ1 hξα
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact log_le_log (by linarith) (by exact_mod_cast hLk1 k)
  have hUc : ((Kc + 1 : ℕ) : ℝ) * (c * log L1) ≤ U.card := by
    rw [hcard]; push_cast
    have := Finset.sum_le_sum hWk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  -- logarithms
  have hNr : (1296 : ℝ) ≤ N := by exact_mod_cast (show 1296 ≤ N by omega)
  have hlN : 2 * log 4 + 4 * log 3 ≤ log (N : ℝ) := by
    rw [← log_1296]; exact log_le_log (by norm_num) hNr
  have hlL : log (N : ℝ) < log 4 + 2 * log L1 := by
    have h1 : (N : ℝ) < 4 * (L1 : ℝ) ^ 2 := by
      have : (N : ℝ) < ((L1 + 1) ^ 2 : ℕ) := by exact_mod_cast hL1lt
      push_cast at this; nlinarith
    have e : log ((L1 : ℝ) ^ 2) = 2 * log L1 := by rw [log_pow]; push_cast; ring
    rw [← e, ← log_mul (by norm_num) (by positivity)]
    exact log_lt_log (by linarith) h1
  have hlx : log (L1 : ℝ) - log 3 < log ((x + 1 : ℕ) : ℝ) := by
    set X : ℝ := ((x + 1 : ℕ) : ℝ) with hXdef
    have hX0 : 0 < X := by rw [hXdef]; exact_mod_cast Nat.succ_pos x
    have hL1pos : (0 : ℝ) < L1 := by linarith
    have h1 : (L1 : ℝ) < X * 3 := by
      have h2 : (N : ℝ) < X * (3 * L1) := by rw [hXdef]; exact_mod_cast hxlt
      have h3 : (L1 : ℝ) ^ 2 ≤ N := by exact_mod_cast hL1sq
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_left h hL1pos.le
      nlinarith
    rw [sub_lt_iff_lt_add, ← log_mul hX0.ne' (by norm_num)]
    exact log_lt_log hL1pos h1
  have hlK : log ((x + 1 : ℕ) : ℝ) ≤ ((Kc + 1 : ℕ) : ℝ) * log lam := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast (show x + 1 ≤ lam ^ (Kc + 1) by omega)
  have hmain := count_arith hc hll hlN hlL hlx hlK
  -- separated subset
  obtain ⟨T, hTU, hTsep, hTcard⟩ := exists_separated_half U
  refine ⟨T, hTU.trans hUsub, hTsep, ?_⟩
  have : c / (32 * log lam) * log (N : ℝ) ^ 2 = (c / (16 * log lam) * log (N : ℝ) ^ 2) / 2 := by
    field_simp; ring
  rw [this]
  linarith

end RealSetup

end Astra.Fourier
