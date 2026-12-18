import Astra.SparseGoal

noncomputable section
open Polynomial NumberField Real
set_option linter.unusedSectionVars false
namespace Astra.Fourier
variable {K : Type*} [Field K] [NumberField K]
namespace RealSetup
variable (S : RealSetup K)

/-- Each nonzero cell coefficient comes from a deviation inside that cell (head plus `d`). -/
lemma support_cellf_card_le {ξ : ℝ} {J G D n : ℕ} (hDG : D + S.d ≤ G) (T : Finset ℕ)
    (hT : ∀ t, J ≤ t → t < J + n * G → 1 / S.Hs ≤ distZ (ξ * S.α ^ t) → t ∈ T) :
    (cellf S.a S.F (rnd ξ S.α) J G D n).support.card ≤ T.card := by
  classical
  have hsub : (cellf S.a S.F (rnd ξ S.α) J G D n).support ⊆ T.image (fun t => (t - J) / G) := by
    intro i hi
    rw [mem_support_iff, coeff_cellf] at hi
    split_ifs at hi with hin
    · obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      have hs' := Finset.mem_range.mp hs
      have hu : us S.F (rnd ξ S.α) (J + i * G + s) ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      have hdev : ¬ ∀ k ≤ S.F.natDegree,
          distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / coeffSum S.F :=
        fun h => hu (us_eq_zero S.F S.F_ne_zero S.hFα _ h)
      push Not at hdev
      obtain ⟨k, hk, hkd⟩ := hdev
      have hkd' : k ≤ S.d := hk
      have hiG : i * G + G ≤ n * G := by
        have := Nat.mul_le_mul_right G (show i + 1 ≤ n by omega); linarith [this]
      refine Finset.mem_image.mpr ⟨J + i * G + s + k, hT _ (by omega) (by omega) hkd, ?_⟩
      have hG : 0 < G := by omega
      rw [show J + i * G + s + k - J = (s + k) + G * i by rw [mul_comm]; omega,
        Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · exact absurd rfl hi
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma no_small_window_sparse {δ ρ δ1 ρ1 : ℝ} {J0 m : ℕ}
    (H : ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ S.α → ∀ n G J D : ℕ, 1 ≤ n → D ≤ G → J0 ≤ J →
      ((n + D + 1 : ℕ) : ℝ) ≤ δ * G → (J : ℝ) ≤ ρ * (n * G) →
      (∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
        distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) →
      (cellf S.a S.F (rnd ξ S.α) J G D n).support.card ≤ m → False)
    (hδ1 : 0 < δ1) (hδ1δ : δ1 ≤ δ) (hδ11 : δ1 ≤ 1) (hρ1 : 0 < ρ1) (hρ1ρ : ρ1 ≤ ρ)
    (hρ11 : ρ1 ≤ 1) {M A : ℕ} (hdM : S.d ≤ M) (hM : 4 ≤ M * ρ1) (hA : 8 * M ≤ δ1 * A) (hA1 : 1 ≤ A)
    {L : ℕ} (hLJ : (J0 : ℝ) + 1 ≤ ρ1 * L / 4) (hdL : S.d ≤ L)
    {ξ : ℝ} (hξ1 : 1 ≤ ξ) (hξ : ξ ≤ S.α)
    (hsmall : (A : ℝ) ^ (2 * (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card) *
      (M ^ 2 * (2 * (10 + S.d))) ≤ δ1 * L)
    (hTm : (S.winDev ξ ⌊ρ1 * L / 4⌋₊ L).card ≤ m) : False := by
  set s := ⌊ρ1 * L / 4⌋₊ with hs
  set T := S.winDev ξ s L with hT
  set m' := T.card with hm
  have hLpos : (0 : ℝ) < L := by
    have : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
    nlinarith
  have hL0 : 0 < L := by exact_mod_cast hLpos
  have hM4 : (4 : ℝ) ≤ M := by nlinarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  obtain ⟨k, hk1, hkA, hq⟩ := dirichlet_int T (fun t => t - s) hL0 hA1
  set k' := M * k with hk'
  set G := L / k' with hG
  set E := M * (G + 1) / A + 2 * k' + 1 with hE
  set w := E + S.d with hw
  set D := 2 * E + S.d + 1 with hD
  set n := k' - 1 with hn
  set J := s + G - w with hJ
  have hk'1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hk'M : M ≤ k' := Nat.le_mul_of_pos_right M hk1
  -- real facts
  have hkr : (k : ℝ) ≤ (A : ℝ) ^ m' := by exact_mod_cast hkA
  have hk'r : (k' : ℝ) = M * k := by rw [hk']; push_cast; ring
  have hF1 : (k' : ℝ) ^ 2 * (2 * (10 + S.d)) ≤ δ1 * L := by
    have h1 : (k' : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (A : ℝ) ^ (2 * m') := by
      rw [hk'r, mul_pow, pow_mul]
      have : (k : ℝ) ^ 2 ≤ ((A : ℝ) ^ m') ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkr 2
      have : ((A : ℝ) ^ m') ^ 2 = ((A : ℝ) ^ 2) ^ m' := by rw [← pow_mul, ← pow_mul, mul_comm]
      nlinarith [sq_nonneg (M : ℝ)]
    have h2 : (0 : ℝ) ≤ 2 * (10 + S.d) := by positivity
    calc (k' : ℝ) ^ 2 * (2 * (10 + S.d)) ≤ (M : ℝ) ^ 2 * (A : ℝ) ^ (2 * m') * (2 * (10 + S.d)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = (A : ℝ) ^ (2 * m') * (M ^ 2 * (2 * (10 + S.d))) := by ring
      _ ≤ δ1 * L := hsmall
  have hk'0 : 0 < k' := by omega
  have hLkN : L < k' * (G + 1) := by
    have h1 := Nat.div_add_mod L k'
    have h2 := Nat.mod_lt L hk'0
    rw [← hG] at h1
    nlinarith
  have hkGN : k' * G ≤ L := Nat.mul_div_le L k'
  have hLk : (L : ℝ) < k' * (G + 1) := by exact_mod_cast hLkN
  have hkG : (k' : ℝ) * G ≤ L := by exact_mod_cast hkGN
  have hEr : (E : ℝ) ≤ M * (G + 1) / A + 2 * k' + 1 := by
    rw [hE]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := M * (G + 1)) (n := A)
    push_cast at this
    linarith
  have hsr : (s : ℝ) ≤ ρ1 * L / 4 := Nat.floor_le (by positivity)
  obtain ⟨hc1, hc2⟩ := cell_arith (s := (s : ℝ)) (d := (S.d : ℝ)) hδ1 hδ11 hρ1 hρ11 hM hA
    (by exact_mod_cast hA1) (by exact_mod_cast hk'M) (by exact_mod_cast hk'1) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hF1 hLk hkG hEr hsr
  -- consequences in ℕ
  have hnD : ((n + D + 1 : ℕ) : ℝ) = k' + 2 * E + S.d + 1 := by
    rw [hn, hD]; push_cast [hk'1]; ring
  have hc1' : ((n + D + 1 : ℕ) : ℝ) ≤ δ1 * G := by rw [hnD]; exact hc1
  have hδG : ((n + D + 1 : ℕ) : ℝ) ≤ δ * G := by
    rw [hnD]; refine hc1.trans (mul_le_mul_of_nonneg_right hδ1δ (Nat.cast_nonneg _))
  have hDG : D ≤ G := by
    have : (D : ℝ) ≤ G := by
      have h1 : (D : ℝ) ≤ ((n + D + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h2 : δ1 * (G : ℝ) ≤ G := by
        have : (0 : ℝ) ≤ G := Nat.cast_nonneg _
        nlinarith
      rw [hnD] at h1; linarith
    exact_mod_cast this
  have hwG : w ≤ G := by omega
  have hJw : J + w = s + G := by omega
  have hsJ0 : J0 ≤ s := by
    rw [hs]; exact Nat.le_floor (by linarith)
  have hJ0 : J0 ≤ J := by omega
  have hnN : n * G + G = k' * G := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hn, Nat.sub_add_cancel hk'1]
  have hreg : J + n * G ≤ s + L := by omega
  have hJr : (J : ℝ) ≤ ρ * (n * G) := by
    have h1 : (J : ℝ) ≤ s + G := by
      have : J ≤ s + G := by omega
      exact_mod_cast this
    have h2 : ((n : ℕ) : ℝ) = k' - 1 := by rw [hn]; push_cast [hk'1]; ring
    rw [h2]
    have h3 : (0 : ℝ) ≤ (k' - 1) * G := by
      have : (1 : ℝ) ≤ k' := by exact_mod_cast hk'1
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h1.trans (hc2.trans (mul_le_mul_of_nonneg_right hρ1ρ h3))
  have hM4N : 4 ≤ M := by exact_mod_cast hM4
  have hn1 : 1 ≤ n := by omega
  -- the cells avoid deviations
  have hcell : ∀ t, s ≤ t → t < s + L + S.d → (1 / S.Hs ≤ distZ (ξ * S.α ^ t)) →
      ∃ Q r : ℤ, ((t - s : ℕ) : ℤ) - G + (E + S.d) = Q * G + r ∧ (S.d : ℤ) < r ∧
        r < 2 * E + S.d := by
    intro t h1 h2 h3
    have htT : t ∈ T := by
      rw [hT, winDev, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨q, hq'⟩ := hq t htT
    have hq'' : (A : ℤ) * |(k : ℤ) * ((t - s : ℕ) : ℤ) - q * L| < L := hq'
    have hp : t - s < L + S.d := by omega
    have hA0 : 0 < A := by omega
    have hM0 : 0 < M := by omega
    exact cell_of_approx (p := t - s) hL0 hA0 hM0 hk1 hdL hp hq'' hG hE
  have hdev := hdev_of_cells (P := fun t => 1 / S.Hs ≤ distZ (ξ * S.α ^ t)) hJw hw hD hreg
    hcell
  have hDdG : D + S.d ≤ G := by
    have h2 : δ1 * (G : ℝ) ≤ G := mul_le_of_le_one_left (Nat.cast_nonneg _) hδ11
    have h3 : ((n + D + 1 : ℕ) : ℝ) ≤ G := hc1'.trans h2
    have h4 : n + D + 1 ≤ G := by exact_mod_cast h3
    have := hdM.trans hk'M
    omega
  have hsupp := S.support_cellf_card_le (ξ := ξ) (J := J) (G := G) (D := D) (n := n) hDdG T
    (fun t h1 h2 h3 => by
      rw [hT, winDev, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, h3⟩)
  exact H ξ hξ1 hξ n G J D hn1 hDG hJ0 hδG hJr
    (fun i hi s' h1 h2 k hk => not_le.mp (hdev i hi s' h1 h2 k hk)) (hsupp.trans hTm)

end RealSetup
end Astra.Fourier
