import Astra.Density.Defs

/-!
# Exact separation of binary sums at rational contraction

For `λ = Q/P` in lowest terms with `P ≥ 2`, distinct `{0,1}`-words of length `n` have distinct
sums `∑ λ^i d_i`, and these sums differ by at least `P^{-(n-1)}` (rational root argument).
Hence there are no exact coincidences (entropy of `X_n` is `n H(p)`) and the sums are
exponentially separated.
-/

namespace Astra.Density

/-- Integer core: if `∑_{i<n} e_i Q^i P^{n-1-i} = 0` with `|e_i| ≤ 1`, `gcd(P,Q)=1`, `P ≥ 2`,
then all `e_i = 0`. -/
lemma int_relation_zero (P Q : ℤ) (hP : 2 ≤ P) (hcop : IsCoprime P Q) :
    ∀ (n : ℕ) (e : ℕ → ℤ), (∀ i, |e i| ≤ 1) →
      ∑ i ∈ Finset.range n, e i * Q ^ i * P ^ (n - 1 - i) = 0 → ∀ i < n, e i = 0 := by
  intro n
  induction n with
  | zero => intro e _ _ i hi; omega
  | succ n ih =>
    intro e he hsum
    rw [Finset.sum_range_succ] at hsum
    have hsplit : ∑ i ∈ Finset.range n, e i * Q ^ i * P ^ (n + 1 - 1 - i) =
        P * ∑ i ∈ Finset.range n, e i * Q ^ i * P ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hsplit] at hsum
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hsum
    -- `P ∣ e n * Q ^ n`, so `P ∣ e n`
    have hdvd : P ∣ e n * Q ^ n := ⟨-∑ i ∈ Finset.range n, e i * Q ^ i * P ^ (n - 1 - i), by
      linarith⟩
    have hdvd' : P ∣ e n := (hcop.pow_right (n := n)).dvd_of_dvd_mul_right hdvd
    have hen : e n = 0 := by
      rcases hdvd' with ⟨k, hk⟩
      have h1 := he n
      rw [hk, abs_mul] at h1
      by_contra hne
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
      have : 1 ≤ |k| := Int.one_le_abs hk0
      have hPabs : |P| = P := abs_of_pos (by linarith)
      rw [hPabs] at h1
      nlinarith
    rw [hen, zero_mul, add_zero] at hsum
    have hS : ∑ i ∈ Finset.range n, e i * Q ^ i * P ^ (n - 1 - i) = 0 := by
      rcases mul_eq_zero.1 hsum with h | h
      · linarith
      · exact h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih e he hS i h
    · rw [h]; exact hen


lemma den_ge_two (lam : ℚ) (h0 : 0 < lam) (h1 : lam < 1) : 2 ≤ (lam.den : ℤ) := by
  have hpos := lam.den_pos
  by_contra h
  have hd : lam.den = 1 := by omega
  have hl : (lam.num : ℚ) = lam := Rat.intCast_num_of_den_eq_one hd
  have a : (0 : ℚ) < lam.num := by rw [hl]; exact h0
  have b : (lam.num : ℚ) < 1 := by rw [hl]; exact h1
  have a' : 0 < lam.num := by exact_mod_cast a
  have b' : lam.num < 1 := by exact_mod_cast b
  omega

lemma coprime_den_num (lam : ℚ) : IsCoprime (lam.den : ℤ) lam.num := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have := lam.reduced
  simpa [Int.gcd, Nat.coprime_comm] using this

lemma pow_mul_den_pow (lam : ℚ) (n i : ℕ) (hi : i < n) :
    (lam : ℝ) ^ i * (lam.den : ℝ) ^ (n - 1) = (lam.num : ℝ) ^ i * (lam.den : ℝ) ^ (n - 1 - i) := by
  have hd : (lam.den : ℝ) ≠ 0 := by exact_mod_cast lam.den_pos.ne'
  rw [Rat.cast_def, div_pow]
  have : n - 1 = i + (n - 1 - i) := by omega
  rw [this, pow_add]
  have : (n - 1 - i) = (i + (n - 1 - i)) - i := by omega
  rw [← this]
  field_simp

/-- Integer difference vector of two words. -/
def dif (a b : ℕ → Bool) (i : ℕ) : ℤ := (if a i then 1 else 0) - (if b i then 1 else 0)

lemma abs_dif_le (a b : ℕ → Bool) (i : ℕ) : |dif a b i| ≤ 1 := by
  unfold dif; cases a i <;> cases b i <;> simp

lemma dif_eq_zero_iff (a b : ℕ → Bool) (i : ℕ) : dif a b i = 0 ↔ a i = b i := by
  unfold dif; cases a i <;> cases b i <;> simp

lemma den_pow_mul_diff (lam : ℚ) (n : ℕ) (a b : ℕ → Bool) :
    (lam.den : ℝ) ^ (n - 1) *
        (∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (a i) -
          ∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (b i)) =
      ((∑ i ∈ Finset.range n, dif a b i * lam.num ^ i * (lam.den : ℤ) ^ (n - 1 - i) : ℤ) : ℝ) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have h := pow_mul_den_pow lam n i hi'
  have : (lam.den : ℝ) ^ (n - 1) * ((lam : ℝ) ^ i * dig (a i) - (lam : ℝ) ^ i * dig (b i)) =
      ((lam : ℝ) ^ i * (lam.den : ℝ) ^ (n - 1)) * (dig (a i) - dig (b i)) := by ring
  rw [this, h]
  unfold dif dig
  cases a i <;> cases b i <;> push_cast <;> ring

/-- **No exact coincidences.** Distinct binary words of length `n` have distinct sums
when `λ ∈ (0,1)` is rational. -/
theorem word_sum_injective (lam : ℚ) (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) (a b : ℕ → Bool)
    (h : ∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (a i) =
      ∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (b i)) :
    ∀ i < n, a i = b i := by
  have hz := den_pow_mul_diff lam n a b
  rw [h, sub_self, mul_zero] at hz
  have hz' : (∑ i ∈ Finset.range n, dif a b i * lam.num ^ i * (lam.den : ℤ) ^ (n - 1 - i)) = 0 := by
    exact_mod_cast hz.symm
  intro i hi
  exact (dif_eq_zero_iff a b i).1
    (int_relation_zero _ _ (den_ge_two lam h0 h1) (coprime_den_num lam) n (dif a b)
      (abs_dif_le a b) hz' i hi)

/-- **Exponential separation.** Distinct binary words of length `n` have sums at distance at
least `den(λ)^{-(n-1)}`. -/
theorem word_sum_separated (lam : ℚ) (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) (a b : ℕ → Bool)
    (hab : ∃ i < n, a i ≠ b i) :
    1 / (lam.den : ℝ) ^ (n - 1) ≤
      |∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (a i) -
        ∑ i ∈ Finset.range n, (lam : ℝ) ^ i * dig (b i)| := by
  set z : ℤ := ∑ i ∈ Finset.range n, dif a b i * lam.num ^ i * (lam.den : ℤ) ^ (n - 1 - i)
  have hz0 : z ≠ 0 := by
    intro hz
    obtain ⟨i, hi, hne⟩ := hab
    exact hne ((dif_eq_zero_iff a b i).1
      (int_relation_zero _ _ (den_ge_two lam h0 h1) (coprime_den_num lam) n (dif a b)
        (abs_dif_le a b) hz i hi))
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have := Int.one_le_abs hz0
    exact_mod_cast this
  have hdpos : (0 : ℝ) < (lam.den : ℝ) ^ (n - 1) := by
    have : (0 : ℝ) < lam.den := by exact_mod_cast lam.den_pos
    positivity
  have hrel := den_pow_mul_diff lam n a b
  rw [div_le_iff₀ hdpos]
  calc (1 : ℝ) ≤ |(z : ℝ)| := hz1
    _ = _ := by rw [← hrel, abs_mul, abs_of_pos hdpos, mul_comm]

end Astra.Density
