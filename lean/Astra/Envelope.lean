import Astra.Band

/-! # A pointwise bound for the good components of the prefix

Interpolate a uniform Fourier bound with a fourth-order spatial tail.
The step sizes are bounded, so the two denominators need only be
compared over distances at most k. This avoids differentiating a
product of k Fourier factors.
-/
open Real
namespace Astra.Information
noncomputable section

def bell (x : ℝ) := 1 / (1 + x^2)
lemma bell_pos (x : ℝ) : 0 < bell x := by unfold bell; positivity

theorem bell_shift {x y R : ℝ} (h : |x-y| ≤ R) :
    bell x ≤ (2 + 2*R^2) * bell y := by
  have h1 : (x-y)^2 ≤ R^2 := by nlinarith [sq_abs (x-y), abs_nonneg (x-y)]
  unfold bell
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2*x-y),sq_nonneg (R*x)]

def saving (a : ℝ) (k : ℕ) := (√(contraction a))^k * (2 + 2*(k:ℝ)^2)

structure Averaged (a M : ℝ) (k : ℕ) (u v : ℝ → ℝ) : Prop where
  freq : Annular (contraction a ^ k * M) u
  high : ∀ x, ∃ y, |x-y| ≤ (k:ℝ)/2 ∧ |u x| ≤ M * bell y ^ 2
  low : ∀ x, ∃ y, |x-y| ≤ (k:ℝ)/2 ∧ bell y ≤ v x

variable {M a : ℝ} {k : ℕ} {u v : ℝ → ℝ}

theorem Averaged.start (hu : Annular M u) (ht : ∀ x, |u x| ≤ M * bell x ^ 2) (a : ℝ) :
    Averaged a M 0 u bell :=
  ⟨by simpa using hu,fun x => ⟨x,by simp,ht x⟩,fun x => ⟨x,by simp,le_rfl⟩⟩

private lemma half_step {x y d : ℝ} (hd : d ≤ 1) (hd0 : 0 ≤ d)
    (h : |x - d/2 - y| ≤ (k:ℝ)/2 ∨ |x + d/2 - y| ≤ (k:ℝ)/2) :
    |x-y| ≤ ((k+1 : ℕ):ℝ)/2 := by
  simp only [abs_le] at h ⊢
  push_cast
  rcases h with h | h <;> constructor <;> linarith

theorem Averaged.step (h : Averaged a M k u v) (ha : 0 < a) {d : ℝ}
    (hd : d ∈ Set.Icc a (1/64)) :
    Averaged a M (k+1) (symAvg d u) (symAvg d v) := by
  have hd' : d ≤ 1 := hd.2.trans (by norm_num)
  have hd0 := ha.le.trans hd.1
  refine ⟨by rw [pow_succ',mul_assoc]; exact h.freq.step ha hd,?_,?_⟩
  · intro x
    have hab : |symAvg d u x| ≤ (|u (x-d/2)| + |u (x+d/2)|)/2 := by
      rw [symAvg,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    rcases le_total |u (x-d/2)| |u (x+d/2)| with he | he
    · obtain ⟨y,hy,hb⟩ := h.high (x+d/2)
      exact ⟨y,half_step hd' hd0 (.inr hy),by linarith⟩
    obtain ⟨y,hy,hb⟩ := h.high (x-d/2)
    exact ⟨y,half_step hd' hd0 (.inl hy),by linarith⟩
  intro x
  unfold symAvg
  rcases le_total (v (x-d/2)) (v (x+d/2)) with he | he
  · obtain ⟨y,hy,hb⟩ := h.low (x-d/2)
    exact ⟨y,half_step hd' hd0 (.inl hy),by linarith⟩
  obtain ⟨y,hy,hb⟩ := h.low (x+d/2)
  exact ⟨y,half_step hd' hd0 (.inr hy),by linarith⟩

theorem Averaged.pointwise (h : Averaged a M k u v) (hM : 0 ≤ M)
    (hc : 0 ≤ contraction a) (x : ℝ) :
    |u x| ≤ M * saving a k * v x := by
  obtain ⟨y,hy,hh⟩ := h.high x
  obtain ⟨w,hw,hl⟩ := h.low x
  have hdist : |y-w| ≤ k := by
    rw [abs_le] at hy hw ⊢
    constructor <;> linarith
  have he := (bell_shift hdist).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hp : |u x| ≤ M * (√(contraction a))^k * bell y := by
    have hb := mul_le_mul (h.freq.bound x) hh (abs_nonneg _) (by positivity)
    have hsq : |u x|^2 ≤ (M * (√(contraction a))^k * bell y)^2 := by
      rw [mul_pow,mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul, sq_sqrt hc]
      linarith only [hb]
    exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (bell_pos y).le)
  unfold saving
  exact hp.trans ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ M * (√(contraction a))^k by positivity)).trans_eq (by ring))

end
end Astra.Information
#print axioms Astra.Information.Averaged.pointwise
