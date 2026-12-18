import Renyi.OAim

/-! # An exponential lower-tail estimate for accumulated conditional variance -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) {R δ : ℝ}
    {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

def heat (R : ℝ) := log R * R^4 / 2

lemma heat_pos (hr : 1 < R) : 0 < heat R :=
  div_pos (mul_pos (log_pos hr) (by positivity)) (by norm_num)

def drift (R : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (n : ℕ) (x : Ω) :=
  ∑ j ∈ range n, P.vari R Y c j x

lemma drift_le (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (n : ℕ) (x : Ω) :
    drift P R Y c n x ≤ 4*n := by
  have hh := sum_le_sum (s := range n) fun j _ => P.vari_max hp
    (show 0 < R by linarith) hc j x
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
  exact hh

lemma drift_moment (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (hy : ∀ x, |Y x| ≤ 1)
    (n : ℕ) {p : ℝ} (hs : ∀ x, P.cell (c n) x ≤ p) :
    (P.E (fun x => exp (-heat R * drift P R Y c n x)))^2 ≤
      exp (log 34*n)*9*p * exp (log 2*n) := by
  have h0 : 0 < R := by linarith
  let A := fun x => ∑ j ∈ range n, price P R Y c j x
  let M := fun x => ∑ j ∈ range n, log R * flag (P.miss R R Y c j x)
  have he (x) : -heat R * drift P R Y c n x ≤ A x/2 + M x/2 := by
    unfold A M drift
    rw [mul_sum,sum_div,sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hh := P.poor_pay hp hc h0 h0 le_rfl j x
    have h1 := (div_le_iff₀ (by positivity)).mp (P.vari_min R R Y c j x)
    have h2 := mul_le_mul_of_nonneg_left (show 1 - P.vari R Y c j x*R^4 ≤
      flag (P.aim R R Y c j x) + flag (P.miss R R Y c j x) by linarith) (log_nonneg hr.le)
    unfold price heat
    linarith
  let f := fun x => exp (A x/2)
  let g := fun x => exp (M x/2)
  have h1 (x) : f x ^ 2 = exp (A x) := by unfold f; rw [sq,← exp_add,add_halves]
  have h2 (x) : g x ^ 2 = exp (M x) := by unfold g; rw [sq,← exp_add,add_halves]
  have h3 := P.cauchy f g
  simp_rw [h1,h2] at h3
  refine (pow_le_pow_left₀ (P.nonneg fun _ => (exp_pos _).le) (P.mono
    (fun x => (exp_le_exp.mpr (he x)).trans_eq (exp_add ..))) 2).trans (h3.trans ?_)
  have h4 := aim_sum P hp hr.le hc hy n hs
  have h5 := P.misses hp hc h0 (show exp (log R) ≤ R^2 by rw [exp_log h0]; nlinarith) n
  exact mul_le_mul h4 h5 (P.nonneg fun _ => (exp_pos _).le)
    ((P.nonneg fun _ => (exp_pos _).le).trans h4)

def economical (δ : ℝ) := log 34 + log 2 + log 63 ≤ δ/2

theorem drift_low (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (hy : ∀ x, |Y x| ≤ 1)
    {n : ℕ} (hn : 0 < n) (he : economical δ)
    (hs : ∀ x, P.cell (c n) x ≤ 7*exp (-δ*n)) :
    P.pr (fun x => drift P R Y c n x < (δ/(8*heat R))*n) ≤ exp (-(δ/8)*n) := by
  have hh := drift_moment P hp hr hc hy n hs
  have hu : P.E (fun x => exp (-heat R * drift P R Y c n x)) ≤ exp (-(δ/4)*n) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    refine hh.trans ?_
    rw [show exp (log 34*n)*9*(7*exp (-δ*n))*exp (log 2*n) =
        exp (log 34*n)*exp (log 2*n)*exp (-δ*n)*exp (log 63) by
          rw [exp_log (by norm_num : (0:ℝ)<63)]; ring,
      sq,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold economical at he
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left h1 (log_nonneg (by norm_num : (1:ℝ) ≤ 63))]
  have ht := heat_pos hr
  apply (mul_le_mul_iff_right₀ (exp_pos (-(δ/8)*n))).mp
  rw [Law.pr,← exp_add,← P.mul,show -(δ/8)*(n:ℝ) + -(δ/8)*n = -(δ/4)*n by ring]
  refine (P.mono ?_).trans hu
  intro x
  by_cases h : drift P R Y c n x < δ/(8*heat R)*n
  · rw [flag_true h,mul_one,exp_le_exp]
    have h' := mul_lt_mul_of_pos_left h ht
    rw [← mul_assoc,show heat R * (δ / (8 * heat R)) = δ/8 by field_simp] at h'
    linarith
  rw [flag_false h,mul_zero]
  exact (exp_pos _).le

end
end Astra.Orders
