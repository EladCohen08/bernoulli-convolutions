import Renyi.SqMeans

/-! # Weighted iteration on a finite filtration and a bound for failed predictions -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A : Type} [Fintype Ω]

omit [Fintype Ω] in
lemma read_sum {c : ℕ → Ω → A} (hn : ∀ j, Reads (c (j+1)) (c j))
    {t : ℕ → Ω → ℝ} (ht : ∀ j, Reads (c (j+1)) (t j)) (n : ℕ) :
    Reads (c n) (fun x => ∑ j ∈ range n, t j x) := by
  induction n with
  | zero => intro x y _; simp
  | succ n ih =>
    intro x y h
    simp only [sum_range_succ,ih x y (hn n x y h),ht n x y h]

namespace Law
variable (P : Law Ω)
theorem process (hp : P.Full) {c : ℕ → Ω → A} (hn : ∀ j, Reads (c (j+1)) (c j))
    {t : ℕ → Ω → ℝ} (ht : ∀ j, Reads (c (j+1)) (t j))
    {Z : ℕ → Ω → ℝ} {R : ℝ}
    (hs : ∀ j x, (P.given (c j) x).E (fun y => exp (t j y) * Z (j+1) y) ≤
      exp R * Z j x) (n : ℕ) :
    P.E (fun x => exp (∑ j ∈ range n, t j x) * Z n x) ≤ exp (R*n) * P.E (Z 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Reads (c n) (fun x => exp (∑ j ∈ range n, t j x)) :=
      fun x y h => congrArg exp (read_sum hn ht n x y h)
    simp_rw [sum_range_succ,exp_add,mul_assoc]
    rw [← P.tower_mul hp he,Nat.cast_succ,mul_add,mul_one,add_comm (R*_),exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    rw [← mul]
    exact P.mono fun x => by
      rw [mul_left_comm (exp R)]
      exact mul_le_mul_of_nonneg_left (hs n x) (exp_pos _).le

def miss (B b : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  P.vari B Y c j x < 1/b^4 ∧ 1/b < |P.move B Y c j x|

variable {B b r : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

lemma miss_cost (hp : P.Full) (hb : 0 < b) (hr : exp r ≤ b^2)
    (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :
    (P.given (c j) x).E (fun y => exp (r * flag (P.miss B b Y c j y))) ≤ 2 := by
  by_cases h : P.vari B Y c j x < 1/b^4
  · calc
      _ ≤ (P.given (c j) x).E (fun y => 1 + b^4 * P.move B Y c j y ^ 2) := by
        apply Law.mono
        intro y
        by_cases hy : P.miss B b Y c j y
        · rw [flag_true hy,mul_one]
          have hu := (div_lt_iff₀ hb).mp hy.2
          have hz := pow_le_pow_left₀ zero_le_one hu.le 2
          rw [mul_pow,sq_abs] at hz
          linarith only [hr,mul_le_mul_of_nonneg_right hz (sq_nonneg b)]
        rw [flag_false hy,mul_zero,exp_zero]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by
        rw [add,const,mul]
        have he := (lt_div_iff₀ (by positivity)).mp h
        unfold vari at he
        linarith
  have he (y : Ω) (hy : c j y = c j x) : ¬P.miss B b Y c j y := by
    unfold miss vari
    rw [P.given_congr hy]
    exact fun a => h a.1
  have hg := P.given_cong hp (c := c j) (x := x)
    (f := fun y => exp (r * flag (P.miss B b Y c j y))) (g := fun _ => 1)
    (fun y hy => by simp [he y hy])
  rw [hg,const]; norm_num

lemma misses (hp : P.Full) (ht : Tiles B Y c) (hb : 0 < b) (hr : exp r ≤ b^2)
    (n : ℕ) :
    P.E (fun x => exp (∑ j ∈ range n, r * flag (P.miss B b Y c j x))) ≤ exp (log 2*n) := by
  have h (j : ℕ) : Reads (c (j+1)) (fun x => r * flag (P.miss B b Y c j x)) := by
    intro x y he
    simp only [miss,vari,P.given_congr (ht.nest j x y he),P.move_reads ht j x y he]
  simpa using P.process hp ht.nest h (Z := fun _ _ => 1) (R := log 2)
    (fun j x => by simpa [exp_log] using P.miss_cost hp hb hr B Y c j x) n

end Law
end
end Astra.Square
