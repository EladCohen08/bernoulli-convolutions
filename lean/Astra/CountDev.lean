import Astra.CountDevB

/-!
# `SparseCore → ManyDeviations`

Fix `m` with `m + 1 ≥ 4 A log λ`, `λ = ⌈8 / ρ₁⌉ + 1`, `ρ₁ = min (ρ / (m + 1)) 1` (possible as
`λ` grows linearly in `m`). Every window `[s_k, s_k + L_k + d)`, `L_k = L₁ λ^k`, has more than `m`
deviations; there are `≥ log N / (4 log λ)` disjoint windows inside `[1, N]`.
-/

noncomputable section
open Polynomial NumberField Real Filter
set_option linter.unusedSectionVars false
namespace Astra.Fourier

/-- Choice of the fixed number of occupied cells. -/
lemma exists_m_lam {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) :
    ∃ m : ℕ, ρ ≤ (m : ℝ) + 1 ∧
      4 * A * log ((⌈8 / min (ρ / ((m : ℝ) + 1)) 1⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
  set c : ℝ := 8 / ρ + 2 with hc
  have hc2 : 2 ≤ c := by have : 0 < 8 / ρ := by positivity
                         linarith
  have h1 : ∀ᶠ x : ℝ in atTop, log x ≤ 1 / (8 * A) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < 1 / (8 * A)),
      eventually_ge_atTop 0] with x hx h0
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg h0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h1.and ((eventually_ge_atTop (8 * A * log c)).and
    ((eventually_ge_atTop ρ).and (eventually_ge_atTop 1))))
  refine ⟨⌈X⌉₊, ?_⟩
  set y : ℝ := (⌈X⌉₊ : ℝ) + 1 with hy
  have hXy : X ≤ y := by have := Nat.le_ceil X; linarith
  obtain ⟨hlog, hlc, hρy, hy1⟩ := hX y hXy
  refine ⟨hρy, ?_⟩
  have hy0 : 0 < y := by linarith
  have hmin : min (ρ / y) 1 = ρ / y := min_eq_left ((div_le_one hy0).mpr hρy)
  rw [hmin]
  have h8 : 8 / (ρ / y) = 8 * y / ρ := by field_simp
  rw [h8]
  set lam : ℕ := ⌈8 * y / ρ⌉₊ + 1 with hlam
  have hlamr : (lam : ℝ) ≤ c * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * y / ρ by positivity)
    have e : c * y = 8 * y / ρ + 2 * y := by rw [hc]; ring
    rw [hlam]; push_cast; linarith
  have hlam1 : (1 : ℝ) ≤ lam := by rw [hlam]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈8 * y / ρ⌉₊]
  have hl : log (lam : ℝ) ≤ log c + log y := by
    rw [← log_mul (by linarith) hy0.ne']
    exact log_le_log (by linarith) hlamr
  have e1 : 4 * A * (1 / (8 * A) * y) = y / 2 := by field_simp; ring
  have e2 : 4 * A * log c ≤ y / 2 := by linarith
  have e3 : 4 * A * log y ≤ y / 2 := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * A by positivity)
    linarith
  nlinarith

variable {K : Type*} [Field K] [NumberField K]

theorem manyDeviations_of_sparseCore (S : RealSetup K)
    (hsc : SparseCore S.a S.w0 S.κ S.d) : ManyDeviations S.α S.F := by
  intro Aq hAq
  obtain ⟨ρ, hρ, HW0⟩ := S.window_count_sparse hsc
  obtain ⟨m, hmρ, hmlam⟩ := exists_m_lam hρ hAq
  obtain ⟨L0, HW⟩ := HW0 m
  set ρ1 := min (ρ / ((m : ℝ) + 1)) 1 with hρ1def
  have hρ1 : 0 < ρ1 := lt_min (by positivity) one_pos
  have hρ11 : ρ1 ≤ 1 := min_le_right _ _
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
  refine ⟨B ^ 2 + 1296, fun N hN ξ hξ => ?_⟩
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
      simp only [hW, RealSetup.winDev, Finset.mem_filter, Finset.mem_Ico] at ha hb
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
    simp only [hW, RealSetup.winDev, Finset.mem_filter, Finset.mem_Ico] at htk
    rw [devSet, Finset.mem_filter, Finset.mem_Icc]
    have h1 := hmono (Nat.zero_le k)
    have h2 := hLkN k hk'
    have h3 := hskL k
    refine ⟨⟨by omega, by omega⟩, htk.2⟩
  -- counting
  have hcard : U.card = ∑ k ∈ Finset.range (Kc + 1), (W k).card := Finset.card_biUnion hdisj
  have hL1r : (1 : ℝ) ≤ L1 := by exact_mod_cast (show 1 ≤ L1 by omega)
  have hWk : ∀ k ∈ Finset.range (Kc + 1), ((m + 1 : ℕ) : ℝ) ≤ ((W k).card : ℝ) := by
    intro k _
    have h := HW (Lk k) (by have := hLk1 k; omega) ξ hξ1 hξα
    exact_mod_cast h
  have hUc : ((Kc + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ U.card := by
    rw [hcard]; push_cast
    have := Finset.sum_le_sum hWk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  -- logarithms
  have hNr : (1296 : ℝ) ≤ N := by exact_mod_cast (show 1296 ≤ N by omega)
  have hlN : 2 * log 4 + 4 * log 3 ≤ log (N : ℝ) := by
    rw [← RealSetup.log_1296]; exact log_le_log (by norm_num) hNr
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

  have h3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have h4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hKl : log (N : ℝ) / 4 ≤ ((Kc + 1 : ℕ) : ℝ) * log lam := by linarith
  have hK0 : (0 : ℝ) ≤ ((Kc + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hfin : Aq * log (N : ℝ) ≤ ((Kc + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    rw [hm1]
    have h1 : ((Kc + 1 : ℕ) : ℝ) * (4 * Aq * log (lam : ℝ)) ≤
        ((Kc + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hmlam hK0
    have h2 : 4 * Aq * (log (N : ℝ) / 4) ≤ 4 * Aq * (((Kc + 1 : ℕ) : ℝ) * log lam) :=
      mul_le_mul_of_nonneg_left hKl (by positivity)
    have e : ((Kc + 1 : ℕ) : ℝ) * (4 * Aq * log (lam : ℝ)) =
        4 * Aq * (((Kc + 1 : ℕ) : ℝ) * log lam) := by ring
    have e2 : 4 * Aq * (log (N : ℝ) / 4) = Aq * log (N : ℝ) := by ring
    linarith
  have hU : (U.card : ℝ) ≤ ((devSet S.α ξ (1 / coeffSum S.F) N).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hUsub
  linarith

end Astra.Fourier
