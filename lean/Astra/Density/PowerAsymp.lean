import Astra.Density.PowerBlock
import Astra.Density.Reduction

/-!
# Lemma 6: parameter choice and the `(log N)^2` count

For coprime `2 ≤ Q < P < 2Q` we prove `PowerLemma (P/Q) (1/(P+Q))`.
-/

namespace Astra.Density

open Finset Filter Real

lemma ev_log_le (C c : ℝ) (hc : 0 < c) : ∀ᶠ G : ℕ in atTop, C + 6 * Real.log G ≤ c * G := by
  have h1 := Real.isLittleO_log_id_atTop.def (show 0 < c / 12 by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, C ≤ c / 2 * x := by
    filter_upwards [eventually_ge_atTop (2 * |C| / c)] with x hx
    have : 2 * |C| ≤ c * x := by rw [div_le_iff₀ hc] at hx; linarith
    linarith [le_abs_self C]
  have h3 : ∀ᶠ x : ℝ in atTop, C + 6 * Real.log x ≤ c * x := by
    filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3
    simp only [id, Real.norm_eq_abs] at hx1
    have : Real.log x ≤ c / 12 * x := by
      have := le_abs_self (Real.log x); rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx1
      linarith
    linarith
  exact tendsto_natCast_atTop_atTop.eventually h3

/-- Growth conditions that only involve the stride length `G`. -/
lemma big_G (P Q : ℕ) (hQ : 0 < Q) (hQP : Q < P) (A : ℕ)
    (hA : 72 * Real.log P / Real.log ((P : ℝ) / Q) ≤ A) :
    ∃ G1 : ℕ, ∀ G ≥ G1, ∀ w0 m : ℕ, A * w0 ≤ 2 * G → m + 1 ≤ G → 1 ≤ w0 →
      (2 * (m + 1) * (3 * w0 * P ^ (3 * w0) * (P + Q)) + 1) ^ 3 ≤
          ⌊((P : ℝ) / Q) ^ (G / 2)⌋₊ ∧
        4 * ((P : ℝ) / Q) ^ (G / 2) + 1 < ((P : ℝ) / Q) ^ G := by
  set β : ℝ := (P : ℝ) / Q with hβ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hβ1 : 1 < β := by rw [hβ, lt_div_iff₀ hQr]; simp; exact_mod_cast hQP
  have hlβ : 0 < Real.log β := Real.log_pos hβ1
  have hP1 : (1 : ℝ) < P := by have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
                               have : (Q : ℝ) < P := by exact_mod_cast hQP
                               linarith
  have hlP : 0 < Real.log P := Real.log_pos hP1
  have hlPβ : Real.log β ≤ Real.log P := by
    apply Real.log_le_log (by linarith)
    rw [hβ, div_le_iff₀ hQr]
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hA72 : (72 : ℝ) ≤ A := by
    have : 72 ≤ 72 * Real.log P / Real.log β := by
      rw [le_div_iff₀ hlβ]; nlinarith
    linarith
  have hApos : (0 : ℝ) < A := by linarith
  set C1 := Real.log (343 * ((P : ℝ) + Q) ^ 3) + Real.log β with hC1
  obtain ⟨k6, hk6⟩ := pow_unbounded_of_one_lt (6 : ℝ) hβ1
  obtain ⟨G1, hG1⟩ := eventually_atTop.1 (ev_log_le C1 (Real.log β / 4) (by positivity))
  refine ⟨max G1 (2 * k6 + 2), fun G hG w0 m hw0 hm hw01 => ?_⟩
  have hGG1 := hG1 G (le_of_max_le_left hG)
  have hGk : 2 * k6 + 2 ≤ G := le_of_max_le_right hG
  have hβh6 : 6 ≤ β ^ (G / 2) :=
    hk6.le.trans (pow_le_pow_right₀ hβ1.le (by omega))
  have hβ0 : 0 < β := by linarith
  constructor
  · apply Nat.le_floor
    set X := 2 * (m + 1) * (3 * w0 * P ^ (3 * w0) * (P + Q)) + 1 with hX
    have hw0G : w0 ≤ G := by
      have h72 : 72 ≤ A := by exact_mod_cast hA72
      nlinarith
    have hXle : X ≤ 7 * G ^ 2 * (P + Q) * P ^ (3 * w0) := by
      have h1 : 1 ≤ P ^ (3 * w0) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ P + Q := by omega
      have h3 : 2 * (m + 1) * (3 * w0) ≤ 6 * G ^ 2 := by nlinarith
      have h4 : 1 ≤ G ^ 2 * (P + Q) * P ^ (3 * w0) := by
        have : 1 ≤ G := by omega
        have := Nat.one_le_pow 2 G this
        nlinarith [Nat.mul_le_mul this h2, Nat.mul_le_mul (Nat.mul_le_mul this h2) h1]
      rw [hX]
      nlinarith [Nat.mul_le_mul_right ((P + Q) * P ^ (3 * w0)) h3]
    have hXr : (X : ℝ) ≤ 7 * (G : ℝ) ^ 2 * ((P : ℝ) + Q) * (P : ℝ) ^ (3 * w0) := by
      exact_mod_cast hXle
    have hXpos : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    -- logs
    have hG1r : (1 : ℝ) ≤ G := by exact_mod_cast (by omega : 1 ≤ G)
    have hPw : (P : ℝ) ^ (3 * w0) ≤ Real.exp (G * Real.log β / 12) := by
      rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < P) _), Real.log_pow, Real.exp_le_exp]
      have hAw : (A : ℝ) * w0 ≤ 2 * G := by exact_mod_cast hw0
      have : (3 * w0 : ℕ) * Real.log P * A ≤ (G * Real.log β / 12) * A := by
        push_cast
        have hA' : 72 * Real.log P ≤ A * Real.log β := by
          rw [div_le_iff₀ hlβ] at hA; linarith
        nlinarith
      exact le_of_mul_le_mul_right this hApos
    have hcube : (X : ℝ) ^ 3 ≤ 343 * ((P : ℝ) + Q) ^ 3 * (G : ℝ) ^ 6 *
        Real.exp (G * Real.log β / 4) := by
      calc (X : ℝ) ^ 3 ≤ (7 * (G : ℝ) ^ 2 * ((P : ℝ) + Q) * (P : ℝ) ^ (3 * w0)) ^ 3 :=
            pow_le_pow_left₀ hXpos hXr 3
        _ ≤ (7 * (G : ℝ) ^ 2 * ((P : ℝ) + Q) * Real.exp (G * Real.log β / 12)) ^ 3 := by
            gcongr
        _ = 343 * ((P : ℝ) + Q) ^ 3 * (G : ℝ) ^ 6 * Real.exp (G * Real.log β / 4) := by
            rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hh : β ^ (G / 2) = Real.exp ((G / 2 : ℕ) * Real.log β) := by
      rw [← Real.exp_log (pow_pos hβ0 _), Real.log_pow]
    have hG2 : ((G : ℝ) - 1) / 2 ≤ ((G / 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod G 2
      have hm2 := Nat.mod_lt G (show 0 < 2 by norm_num)
      have : (G : ℝ) = 2 * ((G / 2 : ℕ) : ℝ) + ((G % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have : ((G % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : G % 2 ≤ 1)
      linarith
    rw [hh, Nat.cast_pow]
    refine hcube.trans ?_
    have hc0 : 0 < 343 * ((P : ℝ) + Q) ^ 3 := by positivity
    rw [← Real.exp_log (show 0 < 343 * ((P : ℝ) + Q) ^ 3 * (G : ℝ) ^ 6 by positivity),
      ← Real.exp_add, Real.exp_le_exp, Real.log_mul hc0.ne' (by positivity), Real.log_pow]
    have := hGG1
    rw [hC1] at this
    push_cast at this ⊢
    nlinarith
  · have h1 : β ^ (G / 2) ≤ β ^ (G - G / 2) := pow_le_pow_right₀ hβ1.le (by omega)
    have h2 : β ^ G = β ^ (G / 2) * β ^ (G - G / 2) := by rw [← pow_add]; congr 1; omega
    rw [h2]
    nlinarith


lemma P5_lt_Q8 (P Q : ℕ) (hQ2 : 2 ≤ Q) (hP2Q : P < 2 * Q) : P ^ 5 < Q ^ 8 := by
  rcases Nat.lt_or_ge Q 4 with hQ | hQ
  · interval_cases Q <;> interval_cases P <;> norm_num
  · calc P ^ 5 < (2 * Q) ^ 5 := Nat.pow_lt_pow_left hP2Q (by norm_num)
      _ = 32 * Q ^ 5 := by ring
      _ ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ (by
          calc 32 ≤ 4 ^ 3 := by norm_num
            _ ≤ Q ^ 3 := Nat.pow_le_pow_left hQ 3)
      _ = Q ^ 8 := by ring

/-- Deviation indicator. -/
noncomputable def devSet (P Q : ℕ) (ξ : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun j => 1 / ((P : ℝ) + Q) ≤ distZ (xs P Q ξ j))

lemma card_I_le (P Q : ℕ) (hQ : 0 < Q) (ξ : ℝ) (s L : ℕ) :
    ((range L).filter (fun i => Δs P Q ξ (s + i) ≠ 0)).card ≤
      2 * (devSet P Q ξ (Ico s (s + L + 1))).card := by
  classical
  set D := devSet P Q ξ (Ico s (s + L + 1))
  set I1 := (range L).filter (fun i => 1 / ((P : ℝ) + Q) ≤ distZ (xs P Q ξ (s + i)))
  set I2 := (range L).filter (fun i => 1 / ((P : ℝ) + Q) ≤ distZ (xs P Q ξ (s + i + 1)))
  have hsub : (range L).filter (fun i => Δs P Q ξ (s + i) ≠ 0) ⊆ I1 ∪ I2 := by
    intro i hi
    rw [mem_filter] at hi
    rw [mem_union, mem_filter, mem_filter]
    by_contra hcon
    push Not at hcon
    exact hi.2 (Δs_eq_zero hQ (s + i) (hcon.1 hi.1) (hcon.2 hi.1))
  have h1 : I1.card ≤ D.card := by
    apply card_le_card_of_injOn (fun i => s + i)
    · intro i hi
      simp only [I1, coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [D, devSet, coe_filter, mem_Ico, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro a _ b _ h; simpa using h
  have h2 : I2.card ≤ D.card := by
    apply card_le_card_of_injOn (fun i => s + i + 1)
    · intro i hi
      simp only [I2, coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [D, devSet, coe_filter, mem_Ico, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro a _ b _ h; simp only at h; omega
  calc _ ≤ (I1 ∪ I2).card := card_le_card hsub
    _ ≤ I1.card + I2.card := card_union_le _ _
    _ ≤ 2 * D.card := by omega


lemma eighth_root (s Y : ℕ) (hs : Y ^ 8 ≤ s) :
    (Y : ℝ) ≤ (s : ℝ) ^ ((1 : ℝ) / 8) ∧ ((s : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = s := by
  constructor
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (Y : ℝ) ^ 8)
      (by exact_mod_cast hs : ((Y : ℝ) ^ 8) ≤ s) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

set_option maxHeartbeats 4000000 in
/-- **One block.** Every window `[s, 33 s]` contains `≥ c₀ log s` deviations. -/
theorem block_count (P Q : ℕ) (hcop : Nat.Coprime P Q) (hQ2 : 2 ≤ Q) (hQP : Q < P)
    (hP2Q : P < 2 * Q) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ s0 : ℕ, ∀ s ≥ s0, ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ (P : ℝ) / Q →
      c0 * Real.log s ≤ (devSet P Q ξ (Ico s (s + 32 * s + 1))).card := by
  have hQ0 : 0 < Q := by omega
  have hP58 := P5_lt_Q8 P Q hQ2 hP2Q
  obtain ⟨A, hA100, hAge⟩ : ∃ A : ℕ, 100 ≤ A ∧ 72 * Real.log P / Real.log ((P : ℝ) / Q) ≤ A :=
    ⟨max 100 ⌈72 * Real.log P / Real.log ((P : ℝ) / Q)⌉₊, le_max_left _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨G1, hG1⟩ := big_G P Q hQ0 hQP A hAge
  have hAr : (100 : ℝ) ≤ A := by exact_mod_cast hA100
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 4 * A ^ 3 + A * (G1 + 1) + 200 := ⟨_, rfl⟩
  refine ⟨1 / (16 * Real.log A), by positivity, Y ^ 8, fun s hs ξ hξ1 hξβ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hs200 : 200 ≤ s := le_trans (le_trans (by omega : 200 ≤ Y) (Nat.le_self_pow (by norm_num) Y)) hs
  obtain ⟨hyY, hy8⟩ := eighth_root s Y hs
  clear hs
  generalize hy : (s : ℝ) ^ ((1 : ℝ) / 8) = y at hyY hy8
  set D := (devSet P Q ξ (Ico s (s + 32 * s + 1))).card with hD
  set L := 32 * s with hL
  set I := (range L).filter (fun i => Δs P Q ξ (s + i) ≠ 0) with hI
  have hIcard : I.card ≤ 2 * D := card_I_le P Q hQ0 ξ s L
  obtain ⟨n, hnA, hnA', happ⟩ := dirichlet A I.card L (by omega) (by omega) I le_rfl
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hYr : (4 * (A : ℝ) ^ 3 + A * (G1 + 1) + 200) ≤ y := by
    rw [hY] at hyY; push_cast at hyY; exact hyY
  have hy0 : 0 < y := by nlinarith [sq_nonneg (A : ℝ)]
  have hy1 : 1 ≤ y := by nlinarith [sq_nonneg (A : ℝ)]
  -- `A^{2D} ≤ y`
  have hAD : (A : ℝ) ^ (2 * D) ≤ y := by
    have hApos : (0 : ℝ) < A := by linarith
    rw [← Real.exp_log (pow_pos hApos _), ← Real.exp_log hy0, Real.exp_le_exp, Real.log_pow, ← hy,
      Real.log_rpow (by linarith)]
    have : (D : ℝ) < Real.log s / (16 * Real.log A) := by
      rw [div_eq_mul_one_div, mul_comm]; exact hlt
    rw [lt_div_iff₀ (by positivity)] at this
    push_cast
    nlinarith
  have hn_le : (n : ℝ) ≤ A * y := by
    have h1 : (n : ℝ) ≤ (A : ℝ) ^ (I.card + 1) := by exact_mod_cast hnA'
    have h2 : (A : ℝ) ^ (I.card + 1) ≤ (A : ℝ) ^ (2 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_succ (A : ℝ) (2 * D)] at h2
    have h3 := mul_le_mul_of_nonneg_right hAD (by linarith : (0 : ℝ) ≤ A)
    linarith
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hy7 : y ≤ y ^ 8 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy6 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
  -- `4 A n² ≤ s`
  have f1 : 4 * A * n ^ 2 ≤ s := by
    have hA0 : (0 : ℝ) ≤ A := by linarith
    have h1 : (n : ℝ) ^ 2 ≤ ((A : ℝ) * y) ^ 2 := pow_le_pow_left₀ (by linarith) hn_le 2
    have h2 : 4 * (A : ℝ) ^ 3 ≤ y ^ 6 := by nlinarith [sq_nonneg (A : ℝ)]
    have h3 : 4 * (A : ℝ) * n ^ 2 ≤ y ^ 8 := by
      calc 4 * (A : ℝ) * n ^ 2 ≤ 4 * A * ((A : ℝ) * y) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * (A : ℝ) ^ 3) * y ^ 2 := by ring
        _ ≤ y ^ 6 * y ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = y ^ 8 := by ring
    rw [hy8] at h3
    exact_mod_cast h3
  -- `G1 n ≤ L`
  have f2 : G1 * n ≤ L := by
    have h1 : (G1 : ℝ) * n ≤ G1 * (A * y) := mul_le_mul_of_nonneg_left hn_le (by positivity)
    have h2 : (G1 : ℝ) * A ≤ y ^ 7 := by
      have : y ≤ y ^ 7 := by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      nlinarith [sq_nonneg (A : ℝ)]
    have h3 : (G1 : ℝ) * n ≤ 32 * y ^ 8 := by
      have : (G1 : ℝ) * (A * y) ≤ y ^ 8 := by
        calc (G1 : ℝ) * (A * y) = (G1 * A) * y := by ring
          _ ≤ y ^ 7 * y := mul_le_mul_of_nonneg_right h2 hy0.le
          _ = y ^ 8 := by ring
      nlinarith
    rw [hy8] at h3
    have : ((G1 * n : ℕ) : ℝ) ≤ ((32 * s : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨G, hG⟩ : ∃ G, G = L / n := ⟨_, rfl⟩
  have f3 : G1 ≤ G := by rw [hG]; exact (Nat.le_div_iff_mul_le (by omega)).2 f2
  have f4 : 128 * A * n ≤ G := by
    rw [hG]; apply (Nat.le_div_iff_mul_le (by omega)).2
    have : 128 * A * n * n = 32 * (4 * A * n ^ 2) := by ring
    rw [this, hL]; exact Nat.mul_le_mul_left 32 f1
  have f5 : n * G ≤ L := by rw [hG, mul_comm]; exact Nat.div_mul_le_self L n
  have f5' : L < n * G + n := by
    rw [hG]; have := Nat.lt_div_mul_add (a := L) (show 0 < n by omega); linarith [mul_comm (L / n) n]
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = n + (G + 1) / A + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * m / 4 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = G / 2 := ⟨_, rfl⟩
  have f6 : (G + 1) / A ≤ (G + 1) / 100 := Nat.div_le_div_left hA100 (by norm_num)
  have f6' : A * ((G + 1) / A) ≤ G + 1 := Nat.mul_div_le (G + 1) A
  have f4' : 12800 * n ≤ G := le_trans (by nlinarith) f4
  have f7 : A * w0 ≤ 2 * G := by
    rw [hw0, mul_add, mul_add, mul_one]
    have : A * n + A + 1 ≤ G := by nlinarith
    omega
  have f8 : 3 * w0 ≤ G := by rw [hw0]; omega
  have f9 : m + 1 ≤ G := by omega
  have f10 : 1 ≤ w0 := by rw [hw0]; exact Nat.le_add_left 1 _
  obtain ⟨hP4, hP5⟩ := hG1 G f3 w0 m f7 f9 f10
  rw [← hh] at hP4 hP5
  have hmt : t ≤ 3 * (m + 1 - t) := by omega
  have htm : t ≤ m + 1 := by omega
  -- products
  have p1 : 8 * ((m + t) * G) ≤ 7 * (n * G) := by
    rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right G (by omega)
  have p2 : 100 * G ≤ n * G := Nat.mul_le_mul_right G (by omega)
  have hP1 : 2 * w0 + (m + t) * G ≤ L := by
    have : 2 * w0 ≤ G := by omega
    nlinarith
  have q1 : n * G ≤ 2 * (m * G) + G := by
    have : n ≤ 2 * m + 1 := by omega
    nlinarith [Nat.mul_le_mul_right G this]
  have q2 : 3 * (m * G) ≤ 4 * (t * G) + 3 * G := by
    have : 3 * m ≤ 4 * t + 3 := by omega
    nlinarith [Nat.mul_le_mul_right G this]
  have q3 : 2 * (m * G) ≤ n * G := by
    have : 2 * m ≤ n := by omega
    nlinarith [Nat.mul_le_mul_right G this]
  have q4 : 2 * h ≤ G := by omega
  have hP6 : 3 * (h + s + 2 * w0 + m * G + 1) + 11 ≤ 5 * t * G := by
    have : n ≤ G := by omega
    nlinarith
  have happrox : ∀ i < L, Δs P Q ξ (s + i) ≠ 0 →
      ∃ q : ℤ, (A : ℤ) * |(n : ℤ) * i - q * L| < L := by
    intro i hi hΔ
    exact happ i (by rw [hI, mem_filter, mem_range]; exact ⟨hi, hΔ⟩)
  exact block_false P Q hcop hQ2 hQP hP58 ξ hξ1 hξβ s L A n G w0 m t h _ (by omega) hn1 hG hw0
    hmt htm hP1 f8 rfl hP4 hP5 hP6 happrox


lemma sum_log_blocks (S : ℕ) (hS : 1 ≤ S) (c0 : ℝ) (hc0 : 0 < c0) (K : ℕ) :
    c0 * Real.log 34 * ((K : ℝ) * (K + 1) / 2) ≤
      ∑ k ∈ range (K + 1), c0 * Real.log ((S * 34 ^ k : ℕ) : ℝ) := by
  have h : ∀ k ∈ range (K + 1), c0 * Real.log 34 * k ≤ c0 * Real.log ((S * 34 ^ k : ℕ) : ℝ) := by
    intro k _
    have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := Real.log_nonneg hSr
    nlinarith
  refine le_trans (le_of_eq ?_) (sum_le_sum h)
  rw [← mul_sum]
  congr 1
  have := Finset.sum_range_id_mul_two (K + 1)
  have h2 : (∑ i ∈ range (K + 1), (i : ℝ)) = ((∑ i ∈ range (K + 1), i : ℕ) : ℝ) := by push_cast; rfl
  rw [h2]
  have h3 : ((∑ i ∈ range (K + 1), i : ℕ) : ℝ) * 2 = ((K + 1) * (K + 1 - 1) : ℕ) := by
    exact_mod_cast this
  simp only [Nat.add_sub_cancel] at h3
  push_cast at h3
  linarith

/-- **The manuscript's Lemma 6 for `P < 2Q`.** -/
theorem powerLemma_rat (P Q : ℕ) (hcop : Nat.Coprime P Q) (hQ2 : 2 ≤ Q) (hQP : Q < P)
    (hP2Q : P < 2 * Q) : PowerLemma ((P : ℝ) / Q) (1 / ((P : ℝ) + Q)) := by
  obtain ⟨c0, hc0, s0, hblock⟩ := block_count P Q hcop hQ2 hQP hP2Q
  set S := max s0 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hl34 : 0 < Real.log 34 := Real.log_pos (by norm_num)
  set sb : ℕ → ℕ := fun k => S * 34 ^ k with hsb
  refine ⟨c0 / (16 * Real.log 34), by positivity, ?_⟩
  -- choose `N0` with `log N ≥ 2 log (34 S) + 4 log 34`
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ N ≥ N0,
      2 * Real.log (34 * S) + 4 * Real.log 34 ≤ Real.log N ∧ 34 * S ≤ N := by
    refine ⟨⌈Real.exp (2 * Real.log (34 * S) + 4 * Real.log 34)⌉₊ + 34 * S, fun N hN => ⟨?_, by omega⟩⟩
    have hNr : Real.exp (2 * Real.log (34 * S) + 4 * Real.log 34) ≤ N := by
      have := Nat.le_ceil (Real.exp (2 * Real.log (34 * S) + 4 * Real.log 34))
      have : ((⌈Real.exp (2 * Real.log (34 * S) + 4 * Real.log 34)⌉₊ : ℕ) : ℝ) ≤ N := by
        exact_mod_cast (le_trans (Nat.le_add_right _ _) hN)
      linarith
    calc 2 * Real.log (34 * S) + 4 * Real.log 34
        = Real.log (Real.exp (2 * Real.log (34 * S) + 4 * Real.log 34)) := (Real.log_exp _).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) hNr
  refine ⟨N0, fun N hN ξ hξ1 hξβ => ?_⟩
  obtain ⟨hlogN, hNS⟩ := hN0 N hN
  set K := Nat.log 34 (N / (34 * S)) with hK
  have hpowK : 34 ^ K ≤ N / (34 * S) := Nat.pow_log_le_self 34 (by
    have : 1 ≤ N / (34 * S) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega)
  have hKlt : N / (34 * S) < 34 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  -- blocks inside `range N`
  set T := (range (K + 1)).biUnion (fun k => devSet P Q ξ (Ico (sb k) (sb k + 32 * sb k + 1)))
  have hTsub : T ⊆ (range N).filter (fun j => 1 / ((P : ℝ) + Q) ≤ distZ (ξ * ((P : ℝ) / Q) ^ j)) := by
    intro j hj
    simp only [T, mem_biUnion, mem_range, devSet, mem_filter, mem_Ico] at hj
    obtain ⟨k, hk, ⟨_, hj2⟩, hdev⟩ := hj
    rw [mem_filter, mem_range]
    refine ⟨?_, hdev⟩
    have h1 : 34 ^ k ≤ 34 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 34 * S * (N / (34 * S)) ≤ N := Nat.mul_div_le N (34 * S)
    have h3 : sb k + 32 * sb k + 1 ≤ 34 * sb k := by simp only [hsb]; nlinarith [Nat.one_le_pow k 34 (by norm_num)]
    have h4 : 34 * sb k ≤ N := by
      simp only [hsb]
      calc 34 * (S * 34 ^ k) = 34 * S * 34 ^ k := by ring
        _ ≤ 34 * S * (N / (34 * S)) := Nat.mul_le_mul_left _ (h1.trans hpowK)
        _ ≤ N := h2
    omega
  have hdisj : Set.PairwiseDisjoint (↑(range (K + 1)))
      (fun k => devSet P Q ξ (Ico (sb k) (sb k + 32 * sb k + 1))) := by
    intro k _ l _ hkl
    simp only [Function.onFun]
    apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_Ico] at hj1 hj2
    rcases lt_or_gt_of_ne hkl with h | h
    · have e1 : sb (k + 1) ≤ sb l := by
        simp only [hsb]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
      have e2 : sb (k + 1) = 34 * sb k := by simp only [hsb]; ring
      have e3 : 1 ≤ sb k := by
        simp only [hsb]; exact Nat.mul_le_mul hS1 (Nat.one_le_pow _ _ (by norm_num))
      omega
    · have e1 : sb (l + 1) ≤ sb k := by
        simp only [hsb]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
      have e2 : sb (l + 1) = 34 * sb l := by simp only [hsb]; ring
      have e3 : 1 ≤ sb l := by
        simp only [hsb]; exact Nat.mul_le_mul hS1 (Nat.one_le_pow _ _ (by norm_num))
      omega
  have hcardT : (T.card : ℝ) = ∑ k ∈ range (K + 1),
      ((devSet P Q ξ (Ico (sb k) (sb k + 32 * sb k + 1))).card : ℝ) := by
    rw [card_biUnion hdisj]; push_cast; rfl
  have hblocks : ∑ k ∈ range (K + 1), c0 * Real.log ((sb k : ℕ) : ℝ) ≤ (T.card : ℝ) := by
    rw [hcardT]
    refine sum_le_sum (fun k _ => ?_)
    have hsk : s0 ≤ sb k := by
      simp only [hsb]
      exact le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
    exact hblock (sb k) hsk ξ hξ1 hξβ
  have hsumK := sum_log_blocks S hS1 c0 hc0 K
  -- `K + 1 ≥ log N / (2 log 34)` and `K ≥ 1`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hKr : Real.log N / (2 * Real.log 34) ≤ (K : ℝ) + 1 := by
    have h1 : N < 34 * S * 34 ^ (K + 1) := by
      have := Nat.lt_mul_div_succ N (show 0 < 34 * S by omega)
      calc N < 34 * S * (N / (34 * S) + 1) := this
        _ ≤ 34 * S * 34 ^ (K + 1) := Nat.mul_le_mul_left _ hKlt
    have h1r : (N : ℝ) < 34 * S * 34 ^ (K + 1) := by exact_mod_cast h1
    have h2 : Real.log N < Real.log (34 * S) + (K + 1) * Real.log 34 := by
      have := Real.log_lt_log hNpos h1r
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ Real.log (34 * S) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ S := by exact_mod_cast hS1
      linarith)
    nlinarith
  have hK1 : (1 : ℝ) ≤ K := by
    have : 2 ≤ Real.log N / (2 * Real.log 34) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ Real.log (34 * S) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ S := by exact_mod_cast hS1
        linarith)
      linarith
    linarith
  have hfinal : c0 / (16 * Real.log 34) * Real.log N ^ 2 ≤
      c0 * Real.log 34 * ((K : ℝ) * (K + 1) / 2) := by
    set u := Real.log N / (2 * Real.log 34) with hu
    have hlogN' : Real.log N = 2 * Real.log 34 * u := by rw [hu]; field_simp
    rw [hlogN']
    have hu0 : 0 ≤ u := by
      rw [hu]; apply div_nonneg _ (by positivity)
      have : 0 ≤ Real.log (34 * S) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ S := by exact_mod_cast hS1
        linarith)
      linarith
    have hKK : u ^ 2 / 2 ≤ (K : ℝ) * (K + 1) := by
      have h1 : u ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hu0 hKr 2
      nlinarith
    have : c0 / (16 * Real.log 34) * (2 * Real.log 34 * u) ^ 2 = c0 * Real.log 34 * (u ^ 2 / 4) := by
      field_simp; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc c0 / (16 * Real.log 34) * Real.log N ^ 2
      ≤ c0 * Real.log 34 * ((K : ℝ) * (K + 1) / 2) := hfinal
    _ ≤ ∑ k ∈ range (K + 1), c0 * Real.log ((S * 34 ^ k : ℕ) : ℝ) := hsumK
    _ ≤ (T.card : ℝ) := hblocks
    _ ≤ _ := by exact_mod_cast card_le_card hTsub

/-- **`RationalPowerLemma` holds** (the manuscript's Lemma 6 for `P < 2Q`). -/
theorem rationalPowerLemma_holds : RationalPowerLemma :=
  fun P Q hcop hQ2 hQP hP2Q => powerLemma_rat P Q hcop hQ2 hQP hP2Q

end Astra.Density
