import Mathlib

/-!
# Algebraic core of the manuscript's Lemma 6 (Siegel step)

Given integer samples `M j` with `Q^G M_{j+1} = P^G M_j + Q^{G-w} c_j`, `|c_j| ≤ V`, a counting
condition and a dominance condition, there is a nonzero integer divisible by `Q^{tG}` of absolute
value at most `B ∑_{i ≤ m} M_i`.
-/

namespace Astra.Density

open Finset

/-- Siegel's lemma by pigeonhole: a nonzero `d ∈ [-B,B]^{m+1}` with `∑ d_i c_{i+j} = 0`, `j < t`. -/
lemma siegel (m t B V : ℕ) (c : ℕ → ℤ) (hc : ∀ j < m + t, |c j| ≤ V)
    (hcount : (2 * ((m + 1) * B * V) + 1) ^ t < (B + 1) ^ (m + 1)) :
    ∃ d : ℕ → ℤ, (∃ i ≤ m, d i ≠ 0) ∧ (∀ i, |d i| ≤ B) ∧
      ∀ j < t, ∑ i ∈ range (m + 1), d i * c (i + j) = 0 := by
  set R : ℤ := (m + 1) * B * V with hR
  set S := Fintype.piFinset (fun _ : Fin (m + 1) => Icc (0 : ℤ) B)
  set T := Fintype.piFinset (fun _ : Fin t => Icc (-R) R)
  let f : (Fin (m + 1) → ℤ) → (Fin t → ℤ) := fun u j => ∑ i : Fin (m + 1), u i * c (i + j)
  have hST : T.card < S.card := by
    simp only [S, T, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
      Fintype.card_fin]
    have h1 : (R + 1 - -R).toNat = 2 * ((m + 1) * B * V) + 1 := by
      have : R + 1 - -R = ((2 * ((m + 1) * B * V) + 1 : ℕ) : ℤ) := by rw [hR]; push_cast; ring
      rw [this, Int.toNat_natCast]
    have h2 : ((B : ℤ) + 1 - 0).toNat = B + 1 := by omega
    rw [h1, h2]; exact hcount
  have hmaps : ∀ u ∈ S, f u ∈ T := by
    intro u hu
    simp only [S, Fintype.mem_piFinset, mem_Icc] at hu
    simp only [T, Fintype.mem_piFinset, mem_Icc]
    intro j
    have hb : |f u j| ≤ R := by
      calc |f u j| ≤ ∑ i : Fin (m + 1), |u i * c (i + j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), (B : ℤ) * V := by
          refine sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (hu i).1]
          exact mul_le_mul (hu i).2 (hc _ (by omega)) (abs_nonneg _) (by positivity)
        _ = R := by simp [hR]; ring
    exact abs_le.1 hb
  obtain ⟨u, hu, v, hv, huv, hfuv⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hST hmaps
  simp only [S, Fintype.mem_piFinset, mem_Icc] at hu hv
  refine ⟨fun i => if h : i < m + 1 then u ⟨i, h⟩ - v ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply huv
    funext i
    have := hall i (by omega)
    simp only [i.isLt, dite_true] at this
    simpa [sub_eq_zero] using this
  · intro i
    by_cases h : i < m + 1
    · simp only [h, dite_true]
      rw [abs_le]; constructor <;> linarith [(hu ⟨i, h⟩).1, (hu ⟨i, h⟩).2, (hv ⟨i, h⟩).1,
        (hv ⟨i, h⟩).2]
    · simp [h]
  · intro j hj
    have hfj := congrFun hfuv ⟨j, hj⟩
    simp only [f] at hfj
    rw [Finset.sum_range (fun i => (if h : i < m + 1 then u ⟨i, h⟩ - v ⟨i, h⟩ else 0) * c (i + j))]
    simp only [Fin.is_lt, dite_true, Fin.eta, sub_mul, sum_sub_distrib]
    rw [sub_eq_zero]
    exact hfj


/-- **Stride core.** -/
theorem stride_core (P Q G w m t B V : ℕ) (hcop : Nat.Coprime P Q) (M c : ℕ → ℤ)
    (hrec : ∀ j < m + t, (Q : ℤ) ^ G * M (j + 1) = (P : ℤ) ^ G * M j + (Q : ℤ) ^ (G - w) * c j)
    (hc : ∀ j < m + t, |c j| ≤ V)
    (hcount : (2 * ((m + 1) * B * V) + 1) ^ t < (B + 1) ^ (m + 1))
    (hpos : ∀ j ≤ m, 0 < M j)
    (hdom : ∀ k ≤ m, (B : ℤ) * ∑ i ∈ range k, M i < M k) :
    ∃ U : ℤ, U ≠ 0 ∧ (Q : ℤ) ^ (t * G) ∣ U ∧ |U| ≤ B * ∑ i ∈ range (m + 1), M i := by
  obtain ⟨d, ⟨i0, hi0, hd0⟩, hdB, hdc⟩ := siegel m t B V c hc hcount
  set U : ℕ → ℤ := fun j => ∑ i ∈ range (m + 1), d i * M (i + j) with hU
  have hstep : ∀ j < t, (Q : ℤ) ^ G * U (j + 1) = (P : ℤ) ^ G * U j := by
    intro j hj
    simp only [hU, mul_sum]
    have : ∀ i ∈ range (m + 1), (Q : ℤ) ^ G * (d i * M (i + (j + 1))) =
        (P : ℤ) ^ G * (d i * M (i + j)) + (Q : ℤ) ^ (G - w) * (d i * c (i + j)) := by
      intro i hi
      have hi' := mem_range.1 hi
      have := hrec (i + j) (by omega)
      rw [show i + (j + 1) = i + j + 1 by ring]
      linear_combination d i * this
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum (s := range (m + 1)) (a := (Q : ℤ) ^ (G - w)),
      hdc j hj, mul_zero, add_zero]
  have hiter : ∀ j ≤ t, (Q : ℤ) ^ (j * G) * U j = (P : ℤ) ^ (j * G) * U 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (by omega)
      rw [show (j + 1) * G = j * G + G by ring, pow_add, pow_add, mul_assoc, h2]
      linear_combination (P : ℤ) ^ G * h1
  have hcopZ : IsCoprime ((Q : ℤ) ^ (t * G)) ((P : ℤ) ^ (t * G)) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using hcop
  refine ⟨U 0, ?_, ?_, ?_⟩
  · -- nonvanishing by dominance of the last nonzero coefficient
    set k := Nat.findGreatest (fun i => d i ≠ 0) m with hk
    have hkd : d k ≠ 0 := Nat.findGreatest_spec (P := fun i => d i ≠ 0) hi0 hd0
    have hkm : k ≤ m := Nat.findGreatest_le m
    have hzero : ∀ i, k < i → i ≤ m → d i = 0 := fun i h1 h2 => by
      have := Nat.findGreatest_is_greatest (P := fun i => d i ≠ 0) h1 h2
      simpa using this
    have hsplit : U 0 = ∑ i ∈ range k, d i * M i + d k * M k := by
      simp only [hU, add_zero]
      rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ m + 1 by omega), sum_range_succ]
      have : ∑ i ∈ Ico (k + 1) (m + 1), d i * M i = 0 :=
        sum_eq_zero (fun i hi => by
          rw [mem_Ico] at hi; rw [hzero i (by omega) (by omega), zero_mul])
      rw [this, add_zero]
    have hlow : |∑ i ∈ range k, d i * M i| ≤ B * ∑ i ∈ range k, M i := by
      calc |∑ i ∈ range k, d i * M i| ≤ ∑ i ∈ range k, |d i * M i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range k, (B : ℤ) * M i := by
          refine sum_le_sum (fun i hi => ?_)
          rw [abs_mul, abs_of_pos (hpos i (by have := mem_range.1 hi; omega))]
          exact mul_le_mul_of_nonneg_right (hdB i) (hpos i (by have := mem_range.1 hi; omega)).le
        _ = _ := by rw [mul_sum]
    have htop : M k ≤ |d k * M k| := by
      rw [abs_mul, abs_of_pos (hpos k hkm)]
      have : 1 ≤ |d k| := Int.one_le_abs hkd
      nlinarith [hpos k hkm]
    have hd := hdom k hkm
    intro h0
    rw [hsplit] at h0
    have : d k * M k = -∑ i ∈ range k, d i * M i := by linarith
    rw [this, abs_neg] at htop
    linarith
  · have h := hiter t le_rfl
    have hdvd : (Q : ℤ) ^ (t * G) ∣ (P : ℤ) ^ (t * G) * U 0 := ⟨U t, by rw [← h]⟩
    exact hcopZ.dvd_of_dvd_mul_left hdvd
  · calc |U 0| ≤ ∑ i ∈ range (m + 1), |d i * M i| := by
          simp only [hU, add_zero]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (m + 1), (B : ℤ) * M i := by
          refine sum_le_sum (fun i hi => ?_)
          rw [abs_mul, abs_of_pos (hpos i (by have := mem_range.1 hi; omega))]
          exact mul_le_mul_of_nonneg_right (hdB i) (hpos i (by have := mem_range.1 hi; omega)).le
      _ = _ := by rw [mul_sum]

end Astra.Density
