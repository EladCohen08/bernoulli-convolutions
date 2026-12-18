import Renyi.GPeak

/-! # Explicit saving when the added copies have smaller atoms -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {q δ g χ : ℝ} {n r : ℕ}
    {P : Law Ω} {X : Ω → ℤ} {Q : Law Γ} {Y : Γ → ℤ}

lemma small_sqrt {t v b : ℝ} (ht : t ≤ v^2*b) (hv : 0 ≤ v) :
    √t ≤ v * √b := by rw [← sqrt_sq hv,← sqrt_mul (sq_nonneg _)] ; exact sqrt_le_sqrt ht

lemma terminal {b : ℝ} (hk : 4*g ≤ δ) (hl : 4*g ≤ (q-1)*(δ/2))
    (hn : log 2 ≤ g*n) (ht : exp (-((q-1)*(χ+δ/2))*n) ≤ b) :
    √b * (√(exp (-(χ+δ)*n)^(q-1)) + √(exp (-(χ+2*δ)*n)/exp (-(χ+δ)*n))*√b) ≤
      b * exp (-g*n) := by
  have hb := (exp_pos _).trans_le ht
  have hz := Nat.cast_nonneg (α := ℝ) n
  have h1 : exp (-(χ+δ)*n)^(q-1) ≤ exp (-(2*g)*n)^2*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    rw [← Real.exp_mul,sq (exp _),← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hl hz]
  have h2 : √(exp (-(χ+2*δ)*n)/exp (-(χ+δ)*n)) ≤ exp (-(2*g)*n) := by
    apply sqrt_le_iff.mpr
    rw [← exp_sub,sq,← exp_add,exp_le_exp]
    exact ⟨(exp_pos _).le,by linarith only [mul_le_mul_of_nonneg_right hk hz]⟩
  have he : exp (-(2*g)*n) + exp (-(2*g)*n) ≤ exp (-g*n) := by
    rw [← two_mul,← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
    linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add (small_sqrt h1 (exp_pos _).le)
    (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg b))) (sqrt_nonneg b)).trans ?_
  rw [← add_mul,mul_left_comm (√b),mul_self_sqrt hb.le,mul_comm _ b]
  exact mul_le_mul_of_nonneg_left he hb.le

lemma blurred (hq : 1 < q) (hk : 4*g ≤ δ) (hl : 4*g ≤ (q-1)*(δ/2))
    (hn : log 2 ≤ g*n) (hp : Peak P X (2^r) (exp (-(χ+2*δ)*n)))
    (ht : exp (-((q-1)*(χ+δ/2))*n) ≤ en Q Y q) (s : Finset ℤ) :
    ∑ i ∈ s, (blur P X (radicand Q Y q) i)^2 ≤
      en Q Y q * exp (-(g/2^r)*n) := by
  have hw := rad_window Q Y hq
  refine (hw.blur_sq P X s).trans ?_
  rw [show -(g/2^r)*(n:ℝ) = (-g*n)/2^r by ring]
  apply hw.iteration _ _ (en_pos Q Y q) (delta_sym P X) r
  exact (hp.delta.survival Q Y hq (exp_pos _)).trans (terminal hk hl hn ht)

end
end Astra.Resolution
