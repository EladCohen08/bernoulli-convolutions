import Astra.Density.PowerSeq

/-!
# One block of the manuscript's Lemma 6, with explicit parameter hypotheses
-/

namespace Astra.Density

open Finset

/-- From a good rational approximation of `n i / L`, the index `i` is within
`w0 = n + (G+1)/A + 1` of a multiple `q G`, `0 ≤ q`, where `G = L / n`. -/
lemma near_multiple (A L n i : ℕ) (hA : 1 ≤ A) (hn : 1 ≤ n) (hi : i < L) (q : ℤ)
    (hq : (A : ℤ) * |(n : ℤ) * i - q * L| < L) :
    0 ≤ q ∧ |(i : ℤ) - q * (L / n : ℕ)| ≤ (n + (L / n + 1) / A + 1 : ℕ) := by
  set G := L / n with hG
  have hL1 : n * G ≤ L := Nat.mul_div_le L n
  have hL2 : L < n * G + n := by
    have := Nat.lt_div_mul_add (a := L) (show 0 < n by omega); rw [hG]; linarith [mul_comm (L / n) n]
  set r : ℤ := (n : ℤ) * i - q * L with hr
  have hrA : (A : ℤ) * |r| < L := hq
  have hAr : |r| < L := by
    have : |r| ≤ (A : ℤ) * |r| := by
      have : (1 : ℤ) ≤ A := by exact_mod_cast hA
      nlinarith [abs_nonneg r]
    linarith
  have hq0 : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have : q * (L : ℤ) ≤ -L := by nlinarith
    have : (0 : ℤ) ≤ (n : ℤ) * i := by positivity
    rw [abs_lt] at hAr
    nlinarith
  have hqn : q ≤ n := by
    by_contra hbig
    push Not at hbig
    have h1 : ((n : ℤ) + 1) * L ≤ q * L := by
      have : (n : ℤ) + 1 ≤ q := by omega
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : (n : ℤ) * i < n * L := by
      have : (i : ℤ) < L := by exact_mod_cast hi
      exact mul_lt_mul_of_pos_left this (by exact_mod_cast hn)
    rw [abs_lt] at hAr
    nlinarith
  refine ⟨hq0, ?_⟩
  set d : ℤ := (i : ℤ) - q * G with hd
  have hnd : (n : ℤ) * d = r + q * ((L : ℤ) - n * G) := by rw [hd, hr]; ring
  have hLG0 : (0 : ℤ) ≤ (L : ℤ) - n * G := by
    have : ((n * G : ℕ) : ℤ) ≤ L := by exact_mod_cast hL1
    push_cast at this; linarith
  have hLG1 : (L : ℤ) - n * G ≤ n - 1 := by
    have : (L : ℤ) < ((n * G + n : ℕ) : ℤ) := by exact_mod_cast hL2
    push_cast at this; linarith
  -- `A n |d| < n (G + 1 + A n)`
  have hbound : (A : ℤ) * n * |d| < n * (G + 1 + A * n) := by
    have e1 : (n : ℤ) * |d| ≤ |r| + q * ((L : ℤ) - n * G) := by
      rw [← abs_of_nonneg (show (0 : ℤ) ≤ n by positivity), ← abs_mul, hnd]
      rw [abs_of_nonneg (show (0 : ℤ) ≤ n by positivity)]
      calc |r + q * ((L : ℤ) - n * G)| ≤ |r| + |q * ((L : ℤ) - n * G)| := abs_add_le _ _
        _ = |r| + q * ((L : ℤ) - n * G) := by
          rw [abs_of_nonneg (mul_nonneg hq0 hLG0)]
    have e2 : q * ((L : ℤ) - n * G) ≤ n * (n - 1) := by
      have : (0 : ℤ) ≤ n - 1 := by have : (1 : ℤ) ≤ n := by exact_mod_cast hn
                                   linarith
      calc q * ((L : ℤ) - n * G) ≤ n * ((L : ℤ) - n * G) :=
            mul_le_mul_of_nonneg_right hqn hLG0
        _ ≤ n * (n - 1) := mul_le_mul_of_nonneg_left hLG1 (by positivity)
    have hA0 : (0 : ℤ) ≤ A := by positivity
    have e3 : (A : ℤ) * (n * |d|) ≤ A * |r| + A * (n * (n - 1)) := by
      have := mul_le_mul_of_nonneg_left (e1.trans (add_le_add_right e2 _)) hA0
      linarith
    have hL2' : (L : ℤ) < n * G + n := by
      have : (L : ℤ) < ((n * G + n : ℕ) : ℤ) := by exact_mod_cast hL2
      push_cast at this; exact this
    nlinarith
  have hbound' : (A : ℤ) * |d| < G + 1 + A * n := by
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
    have : (n : ℤ) * (A * |d|) < n * (G + 1 + A * n) := by linarith
    exact lt_of_mul_lt_mul_left this hn0.le
  -- conclude `|d| ≤ w0`
  have hdiv := Nat.div_add_mod (G + 1) A
  have hmod := Nat.mod_lt (G + 1) (show 0 < A by omega)
  by_contra hcon
  push Not at hcon
  have hc1 : ((n + (G + 1) / A + 1 : ℕ) : ℤ) + 1 ≤ |d| := hcon
  push_cast at hc1
  have hA1 : (1 : ℤ) ≤ A := by exact_mod_cast hA
  have : (A : ℤ) * ((n : ℤ) + ((G + 1) / A : ℕ) + 1 + 1) ≤ A * |d| :=
    mul_le_mul_of_nonneg_left hc1 (by positivity)
  have hdiv' : (A : ℤ) * ((G + 1) / A : ℕ) + ((G + 1) % A : ℕ) = G + 1 := by exact_mod_cast hdiv
  have hmod' : (((G + 1) % A : ℕ) : ℤ) < A := by exact_mod_cast hmod
  nlinarith


lemma count_ok (m t B X : ℕ) (hB : 1 ≤ B) (hX : 1 ≤ X) (hmt : t ≤ 3 * (m + 1 - t))
    (ht : t ≤ m + 1) (hXB : X ^ 3 ≤ B) (V : ℕ) (hXV : X = 2 * (m + 1) * V + 1) :
    (2 * ((m + 1) * B * V) + 1) ^ t < (B + 1) ^ (m + 1) := by
  have h1 : 2 * ((m + 1) * B * V) + 1 ≤ B * X := by rw [hXV]; nlinarith
  have h2 : X ^ t ≤ B ^ (m + 1 - t) :=
    calc X ^ t ≤ X ^ (3 * (m + 1 - t)) := Nat.pow_le_pow_right hX hmt
      _ = (X ^ 3) ^ (m + 1 - t) := by rw [pow_mul]
      _ ≤ B ^ (m + 1 - t) := Nat.pow_le_pow_left hXB _
  calc (2 * ((m + 1) * B * V) + 1) ^ t ≤ (B * X) ^ t := Nat.pow_le_pow_left h1 t
    _ = B ^ t * X ^ t := mul_pow _ _ _
    _ ≤ B ^ t * B ^ (m + 1 - t) := Nat.mul_le_mul_left _ h2
    _ = B ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    _ < (B + 1) ^ (m + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)

lemma geom_le (r a : ℝ) (hr : 1 < r) (ha : 0 ≤ a) (k : ℕ) :
    ∑ i ∈ range k, a * r ^ i ≤ a * r ^ k / (r - 1) := by
  rw [← mul_sum, geom_sum_eq hr.ne', mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

lemma one_le_xs {P Q : ℕ} {ξ : ℝ} (hQ : 0 < Q) (hQP : Q ≤ P) (hξ : 1 ≤ ξ) (j : ℕ) :
    1 ≤ xs P Q ξ j := by
  unfold xs
  have : (1 : ℝ) ≤ (P : ℝ) / Q := by
    rw [le_div_iff₀ (by exact_mod_cast hQ)]; simp; exact_mod_cast hQP
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ ξ * ((P : ℝ) / Q) ^ j := mul_le_mul hξ (one_le_pow₀ this) zero_le_one (by linarith)

lemma zs_bounds {P Q : ℕ} {ξ : ℝ} (j : ℕ) (hx : 1 ≤ xs P Q ξ j) :
    1 ≤ zs P Q ξ j ∧ xs P Q ξ j / 2 ≤ zs P Q ξ j ∧ (zs P Q ξ j : ℝ) ≤ 2 * xs P Q ξ j := by
  have h := abs_sub_round (xs P Q ξ j)
  rw [abs_le] at h
  have hz : (1 / 2 : ℝ) ≤ zs P Q ξ j := by unfold zs; linarith
  refine ⟨?_, by unfold zs; linarith, by unfold zs; linarith⟩
  have : (0 : ℝ) < zs P Q ξ j := by linarith
  have : 0 < zs P Q ξ j := by exact_mod_cast this
  omega

/-- **Block contradiction** (explicit parameters). -/
theorem block_false (P Q : ℕ) (hcop : Nat.Coprime P Q) (hQ2 : 2 ≤ Q) (hQP : Q < P)
    (hP58 : P ^ 5 < Q ^ 8) (ξ : ℝ) (hξ1 : 1 ≤ ξ) (hξβ : ξ ≤ (P : ℝ) / Q)
    (s L A n G w0 m t h B : ℕ) (hA : 1 ≤ A) (hn : 1 ≤ n) (hG : G = L / n)
    (hw0 : w0 = n + (G + 1) / A + 1) (hmt : t ≤ 3 * (m + 1 - t)) (ht : t ≤ m + 1)
    (hP1 : 2 * w0 + (m + t) * G ≤ L) (hP2 : 3 * w0 ≤ G)
    (hB : B = ⌊((P : ℝ) / Q) ^ h⌋₊)
    (hP4 : (2 * (m + 1) * (3 * w0 * P ^ (3 * w0) * (P + Q)) + 1) ^ 3 ≤ B)
    (hP5 : 4 * ((P : ℝ) / Q) ^ h + 1 < ((P : ℝ) / Q) ^ G)
    (hP6 : 3 * (h + s + 2 * w0 + m * G + 1) + 11 ≤ 5 * t * G)
    (happrox : ∀ i < L, Δs P Q ξ (s + i) ≠ 0 →
      ∃ q : ℤ, (A : ℤ) * |(n : ℤ) * i - q * L| < L) : False := by
  have hQ0 : 0 < Q := by omega
  set β : ℝ := (P : ℝ) / Q with hβ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hβ1 : 1 < β := by rw [hβ, lt_div_iff₀ hQr]; simp; exact_mod_cast hQP
  have hβ0 : 0 < β := by linarith
  set w := 3 * w0 with hw
  set V := w * P ^ w * (P + Q) with hV
  set M : ℕ → ℤ := fun j => zs P Q ξ (s + 2 * w0 + j * G) with hM
  -- Step 2: no corrections outside the last `w` positions of each stride
  have hzero : ∀ j < m + t, ∀ r < G - w, Δs P Q ξ (s + (2 * w0 + j * G + r)) = 0 := by
    intro j hj r hr
    by_contra hne
    have hjG : (j + 1) * G ≤ (m + t) * G := Nat.mul_le_mul_right _ (by omega)
    have hiL : 2 * w0 + j * G + r < L := by
      have : 2 * w0 + j * G + r < 2 * w0 + (j + 1) * G := by rw [add_mul]; omega
      omega
    obtain ⟨q, hq⟩ := happrox _ hiL hne
    obtain ⟨hq0, hnear⟩ := near_multiple A L n _ hA hn hiL q hq
    rw [← hG, ← hw0] at hnear
    rw [abs_le] at hnear
    push_cast at hnear
    have hw0pos : (1 : ℤ) ≤ w0 := by exact_mod_cast (hw0 ▸ Nat.le_add_left 1 _ : 1 ≤ w0)
    rcases le_or_gt q j with hqj | hqj
    · have : q * (G : ℤ) ≤ j * G := mul_le_mul_of_nonneg_right hqj (by positivity)
      linarith [hnear.2]
    · have hqj' : ((j : ℤ) + 1) ≤ q := by omega
      have : ((j : ℤ) + 1) * G ≤ q * G := mul_le_mul_of_nonneg_right hqj' (by positivity)
      have hrG : (r : ℤ) + 3 * w0 + 1 ≤ G := by
        have : r + w + 1 ≤ G := by omega
        rw [hw] at this; exact_mod_cast this
      linarith [hnear.1]
  -- Step 3: stride recurrence with bounded corrections
  set c : ℕ → ℤ := fun j => ∑ r ∈ range w,
    (P : ℤ) ^ (w - 1 - r) * (Q : ℤ) ^ r * Δs P Q ξ (s + 2 * w0 + j * G + (G - w + r)) with hc
  have hrec : ∀ j < m + t, (Q : ℤ) ^ G * M (j + 1) = (P : ℤ) ^ G * M j + (Q : ℤ) ^ (G - w) * c j := by
    intro j hj
    set a := s + 2 * w0 + j * G with ha
    have h := stride_rec (P := P) (Q := Q) (ξ := ξ) a G
    have hMj1 : M (j + 1) = zs P Q ξ (a + G) := by
      simp only [hM]; rw [ha]; congr 1; ring
    rw [hMj1, h]
    congr 1
    set f : ℕ → ℤ := fun r => (P : ℤ) ^ (G - 1 - r) * (Q : ℤ) ^ r * Δs P Q ξ (a + r) with hf
    have hsplit := sum_range_add f (G - w) w
    rw [Nat.sub_add_cancel hP2] at hsplit
    rw [hsplit]
    have h0 : ∑ x ∈ range (G - w), f x = 0 := by
      refine sum_eq_zero (fun r hr => ?_)
      have := hzero j hj r (mem_range.1 hr)
      simp only [hf]
      rw [show a + r = s + (2 * w0 + j * G + r) by rw [ha]; ring, this, mul_zero]
    rw [h0, zero_add, hc, mul_sum]
    refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_range.1 hr
    simp only [hf]
    rw [show G - 1 - (G - w + r) = w - 1 - r by omega, pow_add]
    ring
  have hcV : ∀ j < m + t, |c j| ≤ V := by
    intro j _
    calc |c j| ≤ ∑ r ∈ range w, |(P : ℤ) ^ (w - 1 - r) * (Q : ℤ) ^ r *
          Δs P Q ξ (s + 2 * w0 + j * G + (G - w + r))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range w, ((P : ℤ) ^ w * (P + Q)) := by
          refine sum_le_sum (fun r hr => ?_)
          have hr' := mem_range.1 hr
          rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
          have h1 : (Q : ℤ) ^ r ≤ (P : ℤ) ^ r := pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast hQP.le) r
          have h2 : (P : ℤ) ^ (w - 1 - r) * (P : ℤ) ^ r ≤ (P : ℤ) ^ w := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ P)) (by omega)
          have h3 := abs_Δs_le (P := P) (ξ := ξ) hQ0 (s + 2 * w0 + j * G + (G - w + r))
          have h4 : (P : ℤ) ^ (w - 1 - r) * (Q : ℤ) ^ r ≤ (P : ℤ) ^ w :=
            (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
          exact mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
      _ = V := by rw [sum_const, card_range, nsmul_eq_mul, hV]; push_cast; ring
  -- Step 4: sizes of samples
  set y : ℕ → ℝ := fun k => xs P Q ξ (s + 2 * w0 + k * G) with hy
  have hy1 : ∀ k, 1 ≤ y k := fun k => one_le_xs hQ0 hQP.le hξ1 _
  have hyk : ∀ k, y k = y 0 * (β ^ G) ^ k := by
    intro k; simp only [hy, xs]; rw [← pow_mul, show s + 2 * w0 + 0 * G = s + 2 * w0 by ring,
      show s + 2 * w0 + k * G = (s + 2 * w0) + G * k by ring, pow_add]; ring
  have hMb := fun k => zs_bounds (P := P) (Q := Q) (ξ := ξ) (s + 2 * w0 + k * G) (hy1 k)
  have hβG : 5 < β ^ G := by
    have : 1 ≤ β ^ h := one_le_pow₀ hβ1.le
    linarith
  have hsum : ∀ k, (∑ i ∈ range k, (M i : ℝ)) ≤ 2 * y k / (β ^ G - 1) := by
    intro k
    calc (∑ i ∈ range k, (M i : ℝ)) ≤ ∑ i ∈ range k, 2 * y 0 * (β ^ G) ^ i := by
          refine sum_le_sum (fun i _ => ?_)
          have h1 : (M i : ℝ) ≤ 2 * y i := (hMb i).2.2
          rw [hyk i] at h1; linarith
      _ ≤ 2 * y 0 * (β ^ G) ^ k / (β ^ G - 1) :=
          geom_le _ _ (by linarith) (by linarith [hy1 0]) k
      _ = 2 * y k / (β ^ G - 1) := by rw [hyk k]; ring
  have hBβ : (B : ℝ) ≤ β ^ h := by rw [hB]; exact Nat.floor_le (by positivity)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ β ^ h := one_le_pow₀ hβ1.le
    rw [hB]; exact Nat.le_floor (by simpa using this)
  have hdom : ∀ k ≤ m, (B : ℤ) * ∑ i ∈ range k, M i < M k := by
    intro k _
    have hk := hsum k
    have hMk := (hMb k).2.1
    have hpos : 0 < β ^ G - 1 := by linarith
    have key : (B : ℝ) * (∑ i ∈ range k, (M i : ℝ)) < M k := by
      calc (B : ℝ) * (∑ i ∈ range k, (M i : ℝ)) ≤ β ^ h * (2 * y k / (β ^ G - 1)) := by
            apply mul_le_mul hBβ hk (sum_nonneg fun i _ => by
              have := (hMb i).1; simp only [hM]; exact_mod_cast (by omega : (0 : ℤ) ≤ zs P Q ξ (s + 2 * w0 + i * G)))
              (by positivity)
        _ < y k / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ hpos two_pos]
            have := hy1 k
            nlinarith
        _ ≤ M k := hMk
    exact_mod_cast key
  have hMpos : ∀ j ≤ m, 0 < M j := fun j _ => by have := (hMb j).1; simp only [hM]; omega
  -- Step 5: the core
  have hX : 1 ≤ 2 * (m + 1) * V + 1 := by omega
  have hcount := count_ok m t B (2 * (m + 1) * V + 1) hB1 hX hmt ht hP4 V rfl
  obtain ⟨U, hU0, hUdvd, hUle⟩ := stride_core P Q G w m t B V hcop M c hrec hcV hcount hMpos hdom
  -- Step 6: size comparison
  have hUge : (Q : ℤ) ^ (t * G) ≤ |U| := Int.le_of_dvd (abs_pos.2 hU0) ((dvd_abs _ _).2 hUdvd)
  have hUle' : (|U| : ℝ) ≤ B * (2 * y (m + 1) / (β ^ G - 1)) := by
    have : ((|U| : ℤ) : ℝ) ≤ ((B * ∑ i ∈ range (m + 1), M i : ℤ) : ℝ) := by exact_mod_cast hUle
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_left (hsum (m + 1)) (by positivity))
  set E := h + s + 2 * w0 + m * G + 1 with hE
  have hym : y (m + 1) / (β ^ G - 1) ≤ 2 * β ^ (s + 2 * w0 + m * G + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : y (m + 1) = y m * β ^ G := by rw [hyk, hyk m, pow_succ]; ring
    have h2 : y m ≤ β ^ (s + 2 * w0 + m * G + 1) := by
      simp only [hy, xs]
      rw [pow_succ, mul_comm (β ^ _) β]
      exact mul_le_mul_of_nonneg_right hξβ (by positivity)
    rw [h1]
    nlinarith [hy1 m]
  have hQtG : (Q : ℝ) ^ (t * G) ≤ 4 * β ^ E := by
    have h1 : ((Q : ℤ) ^ (t * G) : ℝ) ≤ (|U| : ℝ) := by exact_mod_cast hUge
    push_cast at h1
    calc (Q : ℝ) ^ (t * G) ≤ (|U| : ℝ) := by exact_mod_cast h1
      _ ≤ B * (2 * y (m + 1) / (β ^ G - 1)) := hUle'
      _ ≤ β ^ h * (2 * (2 * β ^ (s + 2 * w0 + m * G + 1))) := by
          apply mul_le_mul hBβ _ (div_nonneg (by linarith [hy1 (m + 1)]) (by linarith))
            (pow_pos hβ0 h).le
          rw [mul_div_assoc]; linarith
      _ = 4 * β ^ E := by
          rw [hE, show h + s + 2 * w0 + m * G + 1 = h + (s + 2 * w0 + m * G + 1) by ring, pow_add]
          ring
  -- `β^5 < Q^3` in the form `P^5 < Q^8`
  have hQpow : ∀ k, (0 : ℝ) < (Q : ℝ) ^ k := fun k => pow_pos hQr k
  have hβ5 : (β ^ E) ^ 5 * (Q : ℝ) ^ (5 * E) ≤ (Q : ℝ) ^ (8 * E) := by
    have e1 : (β ^ E) ^ 5 * (Q : ℝ) ^ (5 * E) = ((P : ℝ) ^ 5) ^ E := by
      rw [hβ, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show E * 5 = 5 * E by ring, div_mul_cancel₀ _ (hQpow _).ne', show 5 * E = E * 5 by ring]
    rw [e1, pow_mul (Q : ℝ) 8]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hP58.le) E
  have h1 : ((Q : ℝ) ^ (t * G)) ^ 5 ≤ (4 * β ^ E) ^ 5 := pow_le_pow_left₀ (by positivity) hQtG 5
  rw [← pow_mul, mul_pow] at h1
  have h2 : (Q : ℝ) ^ (t * G * 5) * (Q : ℝ) ^ (5 * E) ≤ 4 ^ 5 * (Q : ℝ) ^ (8 * E) := by
    calc (Q : ℝ) ^ (t * G * 5) * (Q : ℝ) ^ (5 * E) ≤ 4 ^ 5 * (β ^ E) ^ 5 * (Q : ℝ) ^ (5 * E) :=
          mul_le_mul_of_nonneg_right h1 (hQpow _).le
      _ ≤ 4 ^ 5 * (Q : ℝ) ^ (8 * E) := by rw [mul_assoc]; gcongr
  have h3 : (Q : ℝ) ^ (8 * E) = (Q : ℝ) ^ (3 * E) * (Q : ℝ) ^ (5 * E) := by
    rw [← pow_add]; ring_nf
  rw [h3, ← mul_assoc] at h2
  have h4 := le_of_mul_le_mul_right h2 (hQpow _)
  have h5 : (Q : ℝ) ^ (3 * E + 11) ≤ (Q : ℝ) ^ (t * G * 5) := by
    apply pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rw [show t * G * 5 = 5 * t * G by ring]; exact hP6
  have h6 : (2 : ℝ) ^ 11 ≤ (Q : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hQ2) 11
  rw [pow_add] at h5
  have h7 := hQpow (3 * E)
  nlinarith

end Astra.Density
