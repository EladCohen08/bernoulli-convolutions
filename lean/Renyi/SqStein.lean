import Renyi.SqSteinReal
import Renyi.SqArray

/-! # A conditional concentration bound for small independent increments -/
open Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable (P : ι → Law Ω) {Y : ι → Ω → ℝ} {w : ℝ}

private lemma cube_diff (v y : ℝ) (hy : |y| ≤ 1) :
    y*(v^3 - (v-y)^3) ≤ y^2 * (6*(v-y)^2+4) := by
  have h1 : y^2 ≤ 1 := by nlinarith [sq_abs y,abs_nonneg y]
  have h2 : 3*(v-y)^2 + 3*y*(v-y) + y^2 ≤ 6*(v-y)^2+4 := by
    nlinarith [sq_nonneg (v-y-y)]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg y)]

lemma fourth_acc (hY : ∀ i, (P i).E (Y i) = 0) (hb : ∀ i b, |Y i b| ≤ 1)
    (hv : sumVar P Y ≤ 4) : (bundle P).E (fun x => acc Y x ^ 4) ≤ 256 := by
  have hi (i : ι) : (bundle P).E (fun x => 6*(acc Y x - Y i (x i))^2+4) ≤ 64 := by
    calc
      _ ≤ (bundle P).E (fun x => 12*acc Y x ^ 2+16) := by
        apply Law.mono
        intro x
        have h : Y i (x i) ^ 2 ≤ 1 := by
          nlinarith [sq_abs (Y i (x i)),hb i (x i),abs_nonneg (Y i (x i))]
        nlinarith [sq_nonneg (acc Y x + Y i (x i))]
      _ ≤ 64 := by rw [Law.add,Law.mul,Law.const,variance_acc P hY]; linarith
  simp_rw [show ∀ a : ℝ, a^4 = a*a^3 by intro a; ring]
  rw [stein_identity P hY (fun x => x^3)]
  calc
    _ ≤ ∑ i, (P i).E (fun b => Y i b ^ 2) * 64 := by
      refine sum_le_sum fun i _ => ?_
      refine (Law.mono (bundle P) fun x => cube_diff (acc Y x) (Y i (x i)) (hb i (x i))).trans ?_
      rw [isolated P Y i (fun x => x^2) (fun x => 6*x^2+4)]
      exact mul_le_mul_of_nonneg_left (hi i) (Law.nonneg _ fun _ => sq_nonneg _)
    _ ≤ 256 := by rw [← sum_mul]; unfold sumVar at hv; linarith

lemma potential_step (hY : ∀ i, (P i).E (Y i) = 0) (hw : 0 < w) (hw1 : w ≤ 1)
    (hb : ∀ i b, |Y i b| ≤ w) (hv : sumVar P Y ≤ 4) (a : ℝ) :
    sumVar P Y * (bundle P).E (fun x => pot w (a + acc Y x)) ≤ 41120 * w * pot 1 a := by
  let Q := bundle P
  let f := fun v => bend w (a+v)-bend w a
  have hi (i : ι) : (P i).E (fun b => Y i b ^ 2) * Q.E (fun x => pot w (a+acc Y x)) ≤
      8 * Q.E (fun x => Y i (x i) * (f (acc Y x) - f (acc Y x - Y i (x i)))) := by
    have ht : Q.E (fun x => pot w (a+acc Y x)) ≤
        4 * Q.E (fun x => pot w (a+(acc Y x - Y i (x i)))) := by
      rw [← Q.mul]
      exact Q.mono fun x => pot_near hw (by
        rw [show a+acc Y x-(a+(acc Y x-Y i (x i))) = Y i (x i) by ring]
        exact hb i _)
    refine (mul_le_mul_of_nonneg_left ht (Law.nonneg _ fun _ => sq_nonneg _)).trans ?_
    rw [mul_left_comm,← isolated P Y i (fun x => x^2) (fun x => pot w (a+x))]
    rw [← Q.mul,← Q.mul]
    apply Q.mono
    intro x
    have hh := bend_lower hw (a+(acc Y x - Y i (x i))) (Y i (x i)) (hb i _)
    rw [add_assoc a,sub_add_cancel] at hh
    unfold f
    linarith only [hh]
  have h1 := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← sum_mul,← mul_sum,← stein_identity P hY] at h1
  refine h1.trans ?_
  rw [pot_one,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have h2 := Q.mono fun x => bend_upper hw hw1 a (acc Y x)
  rw [Q.mul,Q.mul,Q.add,Q.const] at h2
  have h4 : Q.E (fun x => acc Y x ^ 4) ≤ 256 :=
    fourth_acc P hY (fun i b => (hb i b).trans hw1) hv
  unfold f at *
  linarith only [h2,mul_le_mul_of_nonneg_left h4 hw.le]

lemma potential_crude (hY : ∀ i, (P i).E (Y i) = 0) (hw : 0 < w) (hw1 : w ≤ 1)
    (hv : sumVar P Y ≤ 4) (a : ℝ) :
    (bundle P).E (fun x => pot w (a + acc Y x)) ≤ 10 * pot 1 a := by
  refine (Law.mono (bundle P) fun x => pot_crude hw hw1 a (acc Y x)).trans ?_
  rw [Law.mul',Law.mul,Law.add,Law.const,variance_acc P hY]
  exact mul_le_mul_of_nonneg_right (by linarith) (pot_pos one_pos _).le

end
end Astra.Square
