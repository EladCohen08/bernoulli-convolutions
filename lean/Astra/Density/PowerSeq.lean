import Astra.Density.Decay
import Astra.Density.PowerCore

/-!
# Sequence facts for the manuscript's Lemma 6

`x_j = ξ (P/Q)^j`, `z_j = round x_j`, `Δ_j = Q z_{j+1} - P z_j`.
-/

namespace Astra.Density

open Finset

variable (P Q : ℕ) (ξ : ℝ)

noncomputable def xs (j : ℕ) : ℝ := ξ * ((P : ℝ) / Q) ^ j
noncomputable def zs (j : ℕ) : ℤ := round (xs P Q ξ j)
noncomputable def Δs (j : ℕ) : ℤ := Q * zs P Q ξ (j + 1) - P * zs P Q ξ j

variable {P Q ξ}

lemma Q_xs_succ (hQ : 0 < Q) (j : ℕ) : (Q : ℝ) * xs P Q ξ (j + 1) = P * xs P Q ξ j := by
  have : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold xs; rw [pow_succ]; field_simp

lemma Δs_real (hQ : 0 < Q) (j : ℕ) : (Δs P Q ξ j : ℝ) =
    (P : ℝ) * (xs P Q ξ j - zs P Q ξ j) - Q * (xs P Q ξ (j + 1) - zs P Q ξ (j + 1)) := by
  unfold Δs; push_cast
  have := Q_xs_succ (ξ := ξ) (P := P) hQ j
  linarith

lemma abs_Δs_le (hQ : 0 < Q) (j : ℕ) : |Δs P Q ξ j| ≤ P + Q := by
  have h := Δs_real (ξ := ξ) (P := P) hQ j
  have e1 : |xs P Q ξ j - zs P Q ξ j| ≤ 1 / 2 := abs_sub_round _
  have e2 : |xs P Q ξ (j + 1) - zs P Q ξ (j + 1)| ≤ 1 / 2 := abs_sub_round _
  have : |(Δs P Q ξ j : ℝ)| ≤ P + Q := by
    rw [h]
    calc |(P : ℝ) * (xs P Q ξ j - zs P Q ξ j) - Q * (xs P Q ξ (j + 1) - zs P Q ξ (j + 1))|
        ≤ |(P : ℝ) * (xs P Q ξ j - zs P Q ξ j)| + |(Q : ℝ) * (xs P Q ξ (j + 1) - zs P Q ξ (j + 1))| :=
          abs_sub _ _
      _ = P * |xs P Q ξ j - zs P Q ξ j| + Q * |xs P Q ξ (j + 1) - zs P Q ξ (j + 1)| := by
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ P * (1 / 2) + Q * (1 / 2) := by gcongr
      _ ≤ P + Q := by have : (0 : ℝ) ≤ P := Nat.cast_nonneg _; have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _; linarith
  exact_mod_cast this

lemma Δs_eq_zero (hQ : 0 < Q) (j : ℕ) (h1 : distZ (xs P Q ξ j) < 1 / ((P : ℝ) + Q))
    (h2 : distZ (xs P Q ξ (j + 1)) < 1 / ((P : ℝ) + Q)) : Δs P Q ξ j = 0 := by
  have h := Δs_real (ξ := ξ) (P := P) hQ j
  have hPQ : (0 : ℝ) < P + Q := by have : (0 : ℝ) < Q := by exact_mod_cast hQ
                                   positivity
  have : |(Δs P Q ξ j : ℝ)| < 1 := by
    rw [h]
    unfold distZ at h1 h2
    calc |(P : ℝ) * (xs P Q ξ j - zs P Q ξ j) - Q * (xs P Q ξ (j + 1) - zs P Q ξ (j + 1))|
        ≤ P * |xs P Q ξ j - zs P Q ξ j| + Q * |xs P Q ξ (j + 1) - zs P Q ξ (j + 1)| := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ < 1 := by
          have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
          have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
          have a1 : (P : ℝ) * |xs P Q ξ j - zs P Q ξ j| ≤ P * (1 / (P + Q)) :=
            mul_le_mul_of_nonneg_left h1.le hP0
          have a2 : (Q : ℝ) * |xs P Q ξ (j + 1) - zs P Q ξ (j + 1)| < Q * (1 / (P + Q)) :=
            mul_lt_mul_of_pos_left h2 hQ0
          have : (P : ℝ) * (1 / (P + Q)) + Q * (1 / (P + Q)) = 1 := by field_simp
          linarith
  have : |Δs P Q ξ j| < 1 := by exact_mod_cast this
  rw [abs_lt] at this; omega

/-- `G` steps of the recurrence. -/
lemma stride_rec (a : ℕ) : ∀ G : ℕ, (Q : ℤ) ^ G * zs P Q ξ (a + G) =
    (P : ℤ) ^ G * zs P Q ξ a + ∑ r ∈ range G, (P : ℤ) ^ (G - 1 - r) * (Q : ℤ) ^ r * Δs P Q ξ (a + r) := by
  intro G
  induction G with
  | zero => simp
  | succ G ih =>
    rw [sum_range_succ, pow_succ, show a + (G + 1) = (a + G) + 1 by ring]
    have hΔ : (Q : ℤ) * zs P Q ξ (a + G + 1) = P * zs P Q ξ (a + G) + Δs P Q ξ (a + G) := by
      unfold Δs; ring
    have hsum : ∑ r ∈ range G, (P : ℤ) ^ (G + 1 - 1 - r) * (Q : ℤ) ^ r * Δs P Q ξ (a + r) =
        P * ∑ r ∈ range G, (P : ℤ) ^ (G - 1 - r) * (Q : ℤ) ^ r * Δs P Q ξ (a + r) := by
      rw [mul_sum]
      refine sum_congr rfl (fun r hr => ?_)
      have := mem_range.1 hr
      rw [show G + 1 - 1 - r = (G - 1 - r) + 1 by omega, pow_succ]; ring
    rw [hsum, show G + 1 - 1 - G = 0 by omega, pow_zero, one_mul]
    calc (Q : ℤ) ^ G * Q * zs P Q ξ (a + G + 1) = (Q : ℤ) ^ G * (Q * zs P Q ξ (a + G + 1)) := by ring
      _ = (Q : ℤ) ^ G * (P * zs P Q ξ (a + G) + Δs P Q ξ (a + G)) := by rw [hΔ]
      _ = P * ((Q : ℤ) ^ G * zs P Q ξ (a + G)) + (Q : ℤ) ^ G * Δs P Q ξ (a + G) := by ring
      _ = _ := by rw [ih]; ring

/-- **Simultaneous Dirichlet approximation by pigeonhole.** -/
lemma dirichlet (A K L : ℕ) (hA : 1 ≤ A) (hL : 0 < L) (I : Finset ℕ) (hI : I.card ≤ K) :
    ∃ n : ℕ, A ≤ n ∧ n ≤ A ^ (K + 1) ∧
      ∀ i ∈ I, ∃ q : ℤ, (A : ℤ) * |(n : ℤ) * i - q * L| < L := by
  classical
  let f : ℕ → (I → Fin A) := fun j i =>
    ⟨(j * A * i.1 % L) * A / L, by
      rw [Nat.div_lt_iff_lt_mul hL]
      have := Nat.mod_lt (j * A * i.1) hL
      nlinarith⟩
  have hcard : (univ : Finset (I → Fin A)).card < (range (A ^ K + 1)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_range]
    calc A ^ I.card ≤ A ^ K := Nat.pow_le_pow_right hA hI
      _ < A ^ K + 1 := Nat.lt_succ_self _
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => mem_univ _)
  rw [mem_range] at hj₁ hj₂
  -- order the two indices
  have key : ∀ a b : ℕ, a < b → b < A ^ K + 1 → f a = f b →
      ∃ n : ℕ, A ≤ n ∧ n ≤ A ^ (K + 1) ∧
        ∀ i ∈ I, ∃ q : ℤ, (A : ℤ) * |(n : ℤ) * i - q * L| < L := by
    intro a b hab hb hf
    refine ⟨(b - a) * A, ?_, ?_, ?_⟩
    · have : 1 ≤ b - a := by omega
      nlinarith
    · rw [pow_succ]
      exact Nat.mul_le_mul_right A (by omega)
    · intro i hi
      have hfi := congrArg (fun g => (g ⟨i, hi⟩ : ℕ)) hf
      simp only [f] at hfi
      set ra := a * A * i % L
      set rb := b * A * i % L
      set κ := ra * A / L
      -- bounds on `ra * A` and `rb * A`
      have h1 : κ * L ≤ ra * A := Nat.div_mul_le_self _ _
      have h2 : ra * A < κ * L + L := Nat.lt_div_mul_add hL
      have h3 : κ * L ≤ rb * A := by rw [hfi]; exact Nat.div_mul_le_self _ _
      have h4 : rb * A < κ * L + L := by rw [hfi]; exact Nat.lt_div_mul_add hL
      have da := Nat.div_add_mod (a * A * i) L
      have db := Nat.div_add_mod (b * A * i) L
      refine ⟨((b * A * i / L : ℕ) : ℤ) - ((a * A * i / L : ℕ) : ℤ), ?_⟩
      have hni : (((b - a) * A : ℕ) : ℤ) * i = (b * A * i : ℕ) - (a * A * i : ℕ) := by
        push_cast [Nat.cast_sub hab.le]; ring
      have hrel : (((b - a) * A : ℕ) : ℤ) * i -
          (((b * A * i / L : ℕ) : ℤ) - ((a * A * i / L : ℕ) : ℤ)) * L = (rb : ℤ) - ra := by
        rw [hni]
        have da' : ((L * (a * A * i / L) + ra : ℕ) : ℤ) = (a * A * i : ℕ) := by rw [da]
        have db' : ((L * (b * A * i / L) + rb : ℕ) : ℤ) = (b * A * i : ℕ) := by rw [db]
        push_cast at da' db' ⊢
        linarith
      rw [hrel]
      have : (A : ℤ) * |(rb : ℤ) - ra| = |(rb : ℤ) * A - ra * A| := by
        rw [← abs_of_nonneg (show (0 : ℤ) ≤ A by positivity), ← abs_mul]
        rw [abs_of_nonneg (show (0 : ℤ) ≤ A by positivity)]; ring_nf
      rw [this, abs_lt]
      have h1' : ((κ * L : ℕ) : ℤ) ≤ ((ra * A : ℕ) : ℤ) := by exact_mod_cast h1
      have h2' : ((ra * A : ℕ) : ℤ) < ((κ * L + L : ℕ) : ℤ) := by exact_mod_cast h2
      have h3' : ((κ * L : ℕ) : ℤ) ≤ ((rb * A : ℕ) : ℤ) := by exact_mod_cast h3
      have h4' : ((rb * A : ℕ) : ℤ) < ((κ * L + L : ℕ) : ℤ) := by exact_mod_cast h4
      push_cast at h1' h2' h3' h4'
      constructor <;> linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j₁ j₂ h hj₂ hfeq
  · exact key j₂ j₁ h hj₁ hfeq.symm

end Astra.Density
