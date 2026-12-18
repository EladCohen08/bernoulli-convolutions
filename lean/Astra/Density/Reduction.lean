import Astra.Density.Decay
import Astra.Density.Separation

/-!
# Reduction of the target

* `target_iff_sufficiency`: the target is equivalent to its "if" direction alone
  (the "only if" direction is proved in `Necessity`).
* `target_of_main_and_power`: the target follows from the manuscript's Theorem 1 specialised to
  binary digits (`MainAnalyticBinary`) and its Lemma 6 for `P < 2Q` (`RationalPowerLemma`).
  Separation, absence of coincidences, the product formula and the passage from Lemma 6 to
  hypothesis (1) are all proved.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Astra.Density

/-- The sufficient direction of the target. -/
def Sufficiency : Prop :=
  ∀ lam : ℚ, (1 / 2 : ℚ) < lam → lam < 1 → ∀ p : ℝ, 0 < p → p < 1 →
    Real.log (1 / (lam : ℝ)) < Real.binEntropy p → bernoulliConv (lam : ℝ) p ≪ volume

lemma rat_half_lt {lam : ℚ} (h : (1 / 2 : ℚ) < lam) : (1 / 2 : ℝ) < (lam : ℝ) := by
  have : ((1 / 2 : ℚ) : ℝ) < (lam : ℝ) := by exact_mod_cast h
  simpa using this

lemma rat_lt_one {lam : ℚ} (h : lam < 1) : (lam : ℝ) < 1 := by exact_mod_cast h

theorem target_iff_sufficiency : Target ↔ Sufficiency := by
  constructor
  · intro hT lam h0 h1 p hp0 hp1 hH
    exact (hT lam h0 h1 p hp0 hp1).2 hH
  · intro hS lam h0 h1 p hp0 hp1
    exact ⟨entropy_gt_of_ac (rat_half_lt h0) (rat_lt_one h1) hp0 hp1, hS lam h0 h1 p hp0 hp1⟩

/-- Exponential separation of the binary sums (distinct words). -/
def ExpSeparated (lam : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (a b : ℕ → Bool), (∃ i < n, a i ≠ b i) →
    Real.exp (-C * n) ≤ |∑ i ∈ Finset.range n, lam ^ i * dig (a i) -
      ∑ i ∈ Finset.range n, lam ^ i * dig (b i)|

theorem expSeparated_rat (lam : ℚ) (h0 : 0 < lam) (h1 : lam < 1) : ExpSeparated (lam : ℝ) := by
  refine ⟨Real.log lam.den, fun n a b hab => (le_trans ?_ (word_sum_separated lam h0 h1 n a b hab))⟩
  have hd : (1 : ℝ) ≤ lam.den := by exact_mod_cast lam.den_pos
  have hd0 : (0 : ℝ) < lam.den := by linarith
  rw [show -Real.log lam.den * n = -(n * Real.log lam.den) by ring, Real.exp_neg,
    ← Real.log_pow, Real.exp_log (pow_pos hd0 n), ← one_div]
  apply one_div_le_one_div_of_le (pow_pos hd0 _)
  exact pow_le_pow_right₀ hd (Nat.sub_le n 1)

/-- **The manuscript's Theorem 1, specialised to `{0,1}` digits.** (With distinct words separated,
there are no coincidences, so the entropy rate `h` is `H(p)`.) See `Astra.DensityResult`. -/
def MainAnalyticBinary : Prop :=
  ∀ lam p : ℝ, 0 < lam → lam < 1 → 0 < p → p < 1 → ExpSeparated lam →
    Real.log (1 / lam) < Real.binEntropy p → FourierDecay (bernoulliConv lam p) →
      bernoulliConv lam p ≪ volume

/-- **The manuscript's Lemma 6 for `P < 2Q`** (`β = P/Q`, threshold `1/(P+Q)`). See `Astra.Density.PowerAsymp`. -/
def RationalPowerLemma : Prop :=
  ∀ P Q : ℕ, Nat.Coprime P Q → 2 ≤ Q → Q < P → P < 2 * Q →
    PowerLemma ((P : ℝ) / Q) (1 / ((P : ℝ) + Q))

lemma rat_num_den_facts (lam : ℚ) (h0 : (1 / 2 : ℚ) < lam) (h1 : lam < 1) :
    ∃ P Q : ℕ, Nat.Coprime P Q ∧ 2 ≤ Q ∧ Q < P ∧ P < 2 * Q ∧ (lam : ℝ) = Q / P := by
  have hpos : 0 < lam := lt_trans (by norm_num) h0
  have hnum : 0 < lam.num := Rat.num_pos.2 hpos
  set Q := lam.num.toNat with hQ
  set P := lam.den with hP
  have hQz : (Q : ℤ) = lam.num := Int.toNat_of_nonneg hnum.le
  have hlam : (lam : ℚ) = (Q : ℚ) / P := by
    rw [← Rat.num_div_den lam]
    congr 1
    exact_mod_cast hQz.symm
  have hPpos : (0 : ℚ) < P := by exact_mod_cast lam.den_pos
  have h1' : (Q : ℚ) < P := by
    have := h1; rw [hlam, div_lt_one hPpos] at this; exact this
  have h0' : (P : ℚ) < 2 * Q := by
    have := h0; rw [hlam, lt_div_iff₀ hPpos] at this; linarith
  refine ⟨P, Q, ?_, ?_, by exact_mod_cast h1', by exact_mod_cast h0', ?_⟩
  · have := lam.reduced
    rw [Nat.coprime_comm]
    have hn : lam.num.natAbs = Q := by omega
    rwa [hn] at this
  · have hQP' : Q < P := by exact_mod_cast h1'
    have hPQ' : P < 2 * Q := by exact_mod_cast h0'
    omega
  · have : ((lam : ℚ) : ℝ) = ((Q / P : ℚ) : ℝ) := by rw [hlam]
    rw [this]; push_cast; rfl

/-- **Conditional sufficiency.** -/
theorem sufficiency_of_main_and_power (hM : MainAnalyticBinary) (hP : RationalPowerLemma) :
    Sufficiency := by
  intro lam h0 h1 p hp0 hp1 hH
  have hl0 : (0 : ℝ) < lam := lt_trans (by norm_num) (rat_half_lt h0)
  have hl1 := rat_lt_one h1
  obtain ⟨P, Q, hcop, hQ2, hQP, hP2Q, hlamPQ⟩ := rat_num_den_facts lam h0 h1
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hβ : 1 / (lam : ℝ) = (P : ℝ) / Q := by rw [hlamPQ, one_div_div]
  have hpow := hP P Q hcop hQ2 hQP hP2Q
  rw [← hβ] at hpow
  have hδ : (0 : ℝ) < 1 / ((P : ℝ) + Q) := by positivity
  exact hM lam p hl0 hl1 hp0 hp1 (expSeparated_rat lam (lt_trans (by norm_num) h0) h1) hH
    (fourierDecay_of_power hl0 hl1 hp0 hp1 hδ hpow)

/-- **Conditional target.** -/
theorem target_of_main_and_power (hM : MainAnalyticBinary) (hP : RationalPowerLemma) : Target :=
  target_iff_sufficiency.2 (sufficiency_of_main_and_power hM hP)

end Astra.Density
