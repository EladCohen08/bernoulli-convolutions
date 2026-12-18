import Renyi.RGap

/-! # Moving the centre by a period to control all earlier charges -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {k : ℝ → ℝ} {K A : ℝ}

def Align (β : ℝ) (k : ℝ → ℝ) (A : ℝ) :=
  ∀ (n : ℕ) (v : ℝ), ∃ d : ℤ,
    (∀ t : ℝ, score β k n (t+d) = score β k n t) ∧
    (∀ t : ℝ, orbit β k (Nat.sqrt n) (β⁻¹^n*(t+d)) = orbit β k (Nat.sqrt n) (β⁻¹^n*t)) ∧
    ∀ t : ℝ, |β⁻¹^n*t - v| ≤ 1 → ∀ j ≤ n, charge β k j (β⁻¹^n*(t+d)) ≤ A

lemma rational_shift {a b : ℝ} (hb : b ≠ 0) {i n : ℕ} (hi : i ≤ n) (c : ℝ) :
    (a/b)^i * (b^n*c) = a^i*b^(n-i)*c := by
  rw [div_pow,← mul_assoc,div_mul_eq_mul_div,mul_div_assoc,div_eq_mul_inv,← pow_sub₀ _ hb hi]

lemma charge_period (h : Dyad.Path.Suitable k K) (m : ℤ) (n : ℕ) (z : ℝ)
    (j : ℕ) (hj : j ≤ n) :
    charge (3/2) k j (z+3^n*m) = charge (3/2) k j z := by
  apply sum_congr rfl
  intro i hi
  have he : (3/2:ℝ)⁻¹^i * (3^n*m) = (↑((2:ℤ)^i*3^(n-i)*m):ℝ) := by
    push_cast
    rw [show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
    exact rational_shift (by norm_num) ((mem_range.mp hi).le.trans hj) _
  rw [mul_add,he,h.period]

lemma orbit_period (h : Dyad.Path.Suitable k K) (m : ℤ) (n : ℕ) (z : ℝ)
    (j : ℕ) (hj : j ≤ n) :
    orbit (3/2) k j (z+2^n*m) = orbit (3/2) k j z := by
  apply sum_congr rfl
  intro i hi
  have he : (3/2:ℝ)^i * (2^n*m) = (↑((3:ℤ)^i*2^(n-i)*m):ℝ) := by
    push_cast
    exact rational_shift (by norm_num) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj) _
  rw [mul_add,he,h.period]

lemma centre (n : ℕ) (b : ℤ) : ∃ m r : ℤ, b + 2^n*m = 3^n*r := by
  obtain ⟨x,y,hxy⟩ := Dyad.coprime n n
  exact ⟨-b*x,b*y,by linear_combination -b*hxy⟩

theorem rational_align (h : Dyad.Path.Suitable k K) (hg : Gentle (3/2) k A) (ha : 0 ≤ A)
    {D : ℝ} (hd : 2*A ≤ D) : Align (3/2) k D := by
  intro n v
  let b := round v
  obtain ⟨m,r,hm⟩ := centre n b
  have hc : (b:ℝ) + 2^n*m = 3^n*r := by exact_mod_cast hm
  let d := (3:ℤ)^n*m
  have h1 (t : ℝ) : (3/2:ℝ)⁻¹^n * (t+d) = (3/2:ℝ)⁻¹^n*t + 2^n*m := by
    rw [mul_add,show (d:ℝ) = 3^n*(m:ℝ) by unfold d; push_cast; rfl,
      show (3/2:ℝ)⁻¹ = 2/3 by norm_num,rational_shift (by norm_num) le_rfl]
    simp
  refine ⟨d,fun t => ?_,fun t => ?_,?_⟩
  · rw [score,score,show (d:ℝ) = 3^n*(m:ℝ) by unfold d; push_cast; rfl,
      charge_period h m n t n le_rfl]
  · rw [h1,orbit_period h m n _ _ (Nat.sqrt_le_self n)]
  intro t ht j hj
  let u := (3/2:ℝ)⁻¹^n*t - b
  have he : (3/2:ℝ)⁻¹^n * (t+d) = u+3^n*r := by
    rw [h1]
    unfold u
    linarith
  have hu : |u| ≤ 2 := by
    refine (abs_sub_le _ v _).trans ?_
    linarith [abs_sub_round v]
  have hw := hg j u 0
  rw [show charge (3/2) k j 0 = 0 by simp [charge,h.zero],sub_zero,sub_zero] at hw
  rw [he,charge_period h r n _ _ hj]
  exact ((le_abs_self _).trans (hw.trans (mul_le_mul_of_nonneg_left hu ha))).trans
    ((mul_comm A 2).le.trans hd)

end
end Astra.Translate
