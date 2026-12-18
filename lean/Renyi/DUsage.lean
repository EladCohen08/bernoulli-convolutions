import Renyi.DBranch

/-! # A noise with small atoms must branch often -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ) (τ : ℝ)

def usage (n : ℕ) (x : Ω) := ∑ j ∈ range n, live P X τ j x

lemma usage_reads (n : ℕ) : Reads (prefixAt X n) (usage P X τ n) := by
  intro x y he
  exact sum_congr rfl fun j hj => live_reads P X τ j x y
    (prefix_reads X (mem_range.mp hj).le x y he)

def pay (n : ℕ) (x : Ω) := exp (-usage P X τ n x) / √(P.cell (prefixAt X n) x)

lemma pay_nn (n : ℕ) (x : Ω) : 0 ≤ pay P X τ n x := by unfold pay; positivity

lemma pay_reads (n : ℕ) : Reads (prefixAt X n) (pay P X τ n) := by
  intro x y he
  rw [pay,pay,P.cell_congr he,usage_reads P X τ n x y he]

lemma pay_step (hp : P.Full) (j : ℕ) (x : Ω) :
    (localLaw P X j x).E (pay P X τ (j+1)) ≤ pay P X τ j x * (1 + √τ) := by
  refine le_trans (b := pay P X τ j x * (exp (-live P X τ j x) * (localLaw P X j x).E
      (fun y => (√(P.chance (prefixAt X j) (prefixAt X (j+1)) y))⁻¹))) ?_
    (mul_le_mul_of_nonneg_left (moment_bit P X hp τ j x) (pay_nn ..))
  rw [← Law.mul,← Law.mul]
  apply le_of_eq
  apply P.given_cong hp
  intro y hy
  rw [← pay_reads P X τ j y x hy,← live_reads P X τ j y x hy]
  have he : usage P X τ (j+1) y = usage P X τ j y + live P X τ j y := sum_range_succ _ _
  rw [pay,pay,he,neg_add,exp_add,Law.chance,sqrt_div (P.cell_pos hp _ _).le]
  have h0 := sqrt_pos_of_pos (P.cell_pos hp (prefixAt X j) y)
  have h1 := sqrt_pos_of_pos (P.cell_pos hp (prefixAt X (j+1)) y)
  field_simp

lemma pay_bound (hp : P.Full) (n : ℕ) : P.E (pay P X τ n) ≤ (1 + √τ)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply P.le
    intro x
    have he : P.cell (prefixAt X 0) x = 1 := by
      rw [P.cell_eq]
      simp [prefixAt,low,Law.pr]
    simp [pay,he,usage]
  | succ n ih =>
    rw [← P.tower hp (prefixAt X n),pow_succ]
    refine (P.mono (fun x => pay_step P X τ hp n x)).trans ?_
    rw [Law.mul']
    exact mul_le_mul_of_nonneg_right ih (by positivity)

variable {P X} {n : ℕ} {δ : ℝ}

lemma final_atom (h : Noise P X 2 δ n) (x : Ω) :
    P.cell (prefixAt X n) x ≤ 3 * exp (-δ*n) := by
  let r := low n (X x)
  have he (y : Ω) : flag (prefixAt X n y = prefixAt X n x) ≤
      flag (X y = r-2^n) + flag (X y = r) + flag (X y = r+2^n) := by
    by_cases hy : prefixAt X n y = prefixAt X n x
    · rw [flag_true hy]
      have ht : -(2:ℤ)^n ≤ X y ∧ X y ≤ 2^n := by exact_mod_cast (abs_le.mp (h.width y))
      have hr := mem_Ico.mp (low_mem n (X x))
      have hh := split_int n (X y)
      rw [join,show low n (X y) = r from hy] at hh
      change 0 ≤ r ∧ r < 2^n at hr
      have hd : -1 ≤ tail n (X y) ∧ tail n (X y) ≤ 1 := by
        have h0 : (0:ℤ) < 2^n := by positivity
        constructor
        · nlinarith
        nlinarith
      have hf : X y = r-2^n ∨ X y = r ∨ X y = r+2^n := by
        have hh' : tail n (X y) = -1 ∨ tail n (X y) = 0 ∨ tail n (X y) = 1 := by omega
        rcases hh' with hx|hx|hx <;> rw [hx] at hh
        · left; linarith
        · right; left; linarith
        right; right; linarith
      rcases hf with hf|hf|hf <;> rw [flag_true hf] <;>
        linarith [flag_nonneg (X y = r-2^n),flag_nonneg (X y = r),flag_nonneg (X y = r+2^n)]
    rw [flag_false hy]
    exact add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)
  rw [P.cell_eq]
  refine (P.mono he).trans ?_
  rw [P.add,P.add]
  change hist P X _ + hist P X _ + hist P X _ ≤ _
  linarith [h.atom (r-2^n),h.atom r,h.atom (r+2^n)]

theorem low_usage (h : Noise P X 2 δ n) (ht : √τ ≤ δ/8) :
    P.pr (fun x => usage P X τ n x < δ/8*n) ≤ 2 * exp (-(δ/4)*n) := by
  have hs (x : Ω) : √(P.cell (prefixAt X n) x) ≤ 2 * exp (-(δ/2)*n) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,(final_atom h x).trans ?_⟩
    rw [mul_pow,sq (exp _),← exp_add,show -(δ/2)*n + -(δ/2)*n = -δ*(n:ℝ) by ring]
    linarith [exp_pos (-δ*n)]
  have he (x : Ω) : flag (usage P X τ n x < δ/8*n) ≤
      (2 * exp (-(δ/2)*n) * exp (δ/8*n)) * pay P X τ n x := by
    by_cases hx : usage P X τ n x < δ/8*n
    · rw [flag_true hx]
      have hc := sqrt_pos_of_pos (P.cell_pos h.full (prefixAt X n) x)
      rw [pay,← mul_div_assoc,le_div_iff₀ hc,one_mul,mul_assoc,← exp_add]
      exact (hs x).trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith)))
    rw [flag_false hx]
    exact mul_nonneg (by positivity) (pay_nn ..)
  refine (P.mono he).trans ?_
  rw [P.mul]
  refine (mul_le_mul_of_nonneg_left ((pay_bound P X τ h.full n).trans
    (pow_le_pow_left₀ (by positivity) (show 1+√τ ≤ exp (δ/8) by
      linarith [add_one_le_exp (δ/8)]) n)) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

end
end Astra.Dyad
