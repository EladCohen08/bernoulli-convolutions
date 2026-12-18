import Renyi.SqProcess
import Renyi.SqGrowth

/-! # Discounting successful predictions by the weighted size of the target interval -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β U K r B b : ℝ} {l a : ℕ} {k : ℝ → ℝ}

def hit (B b z : ℝ) (i : ℤ) := |(i:ℝ)-B*z| ≤ 4*(B/b)

lemma interval_cost (hb : 1 < β) (hn : ∀ x, 0 ≤ k x) (hu : Wide β k U)
    (ha : a ≤ l) (r z : ℝ) (s : Finset ℤ)
    (hs : ∀ i ∈ s, |(i:ℝ)-β^l*z| ≤ 12 * β^l) :
    ∑ i ∈ s, exp (r * flag (hit (β^l) (β^a) z i)) * score β k l i ≤
      U * (mass β k l + exp r * mass β k (l-a)) := by
  have h0 : 0 < β := by linarith
  let p := hit (β^l) (β^a) z
  have he : (∑ i ∈ s.filter p, score β k l i) ≤ U * mass β k (l-a) := by
    refine (sum_le_sum (s := s.filter p) fun i _ => score_anti hn β i (Nat.sub_le l a)).trans ?_
    apply hu _ (β^l*z)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    unfold p hit at hi'
    rw [div_eq_mul_inv,← pow_sub₀ β h0.ne' ha] at hi'
    linarith [pow_pos h0 (l-a)]
  calc
    _ ≤ ∑ i ∈ s, (score β k l i + (if p i then exp r * score β k l i else 0)) := by
      apply sum_le_sum
      intro i _
      change exp (r * flag (p i)) * _ ≤ _
      by_cases h : p i
      · rw [flag_true h,mul_one,ite_eq_left h]
        exact le_add_of_nonneg_left (score_pos ..).le
      simp [h]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,← mul_sum]
      linarith only [hu l _ _ hs,mul_le_mul_of_nonneg_left he (exp_pos r).le]

variable {Ω : Type} [Fintype Ω] {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

namespace Law
variable (P : Law Ω)

def aim (B b : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  hit B b (P.forecast B Y c j x) (c (j+1) x)

lemma poor_pay (hp : P.Full) (ht : Tiles B Y c) (hB : 0 < B) (hb : 0 < b) (he : b ≤ B)
    (j : ℕ) (x : Ω) : P.poor B b Y c j x ≤
      flag (P.aim B b Y c j x) + flag (P.miss B b Y c j x) := by
  by_cases h : P.vari B Y c j x < 1/b^4
  · rw [poor,flag_true h]
    by_cases hg : 1/b < |P.move B Y c j x|
    · rw [flag_true (show P.miss B b Y c j x from ⟨h,hg⟩)]
      exact le_add_of_nonneg_left (flag_nonneg _)
    have ha : P.aim B b Y c j x := by
      have hu := mul_le_mul_of_nonneg_left (le_of_not_gt hg) hB.le
      nth_rw 1 [← abs_of_pos hB] at hu
      have e : B * P.move B Y c j x = P.forecast B Y c (j+1) x - B * P.forecast B Y c j x := by
        rw [move,mul_sub,mul_div_cancel₀ _ hB.ne']
      rw [← abs_mul,e] at hu
      have h1 := P.forecast_close hp ht (j+1) x
      rw [abs_sub_comm] at h1
      unfold aim hit
      have h2 := abs_sub_le ((c (j+1) x:ℝ)) (P.forecast B Y c (j+1) x) (B*P.forecast B Y c j x)
      rw [← mul_div_assoc,mul_one] at hu
      linarith [(one_le_div hb).mpr he]
    rw [flag_true ha]
    exact le_add_of_nonneg_right (flag_nonneg _)
  rw [poor,flag_false h]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)

lemma branch_range (hp : P.Full) (ht : Tiles B Y c) (hb : 1 ≤ B) (j : ℕ)
    (x : Ω) (i : ℤ) (hi : i ∈ branch (c j) (c (j+1)) x) :
    |(i:ℝ)-B*P.forecast B Y c j x| ≤ 12*B := by
  obtain ⟨y,hy,rfl⟩ := in_branch.mp hi
  have h1 := ht.close (j+1) y
  rw [abs_sub_comm,pow_succ',mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left (P.forecast_near hp ht j hy) (show 0 ≤ B by linarith)
  rw [abs_sub_comm] at h2
  have he : |B * (B ^ j * Y y) - B * P.forecast B Y c j x| ≤ B*2 := by
    rw [← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < B)]
    exact h2
  linarith [abs_sub_le ((c (j+1) y:ℝ)) (B * (B ^ j * Y y)) (B * P.forecast B Y c j x)]

def ticket (β : ℝ) (k : ℝ → ℝ) (l : ℕ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  score β k (l*j) (c j x) / P.cell (c j) x

lemma ticket_step (hp : P.Full) (hb : 1 < β) (ht : Tiles (β^l) Y c)
    (hl : Gentle β k K) (hK : 0 ≤ K) (j : ℕ) {x y : Ω} (he : c j y = c j x) :
    P.ticket β k l c (j+1) y ≤ exp (6*K) * P.ticket β k l c j x *
      (score β k l (c (j+1) y) / P.chance (c j) (c (j+1)) y) := by
  have h0 : 0 < β := by linarith
  have h1 : |β⁻¹^l * (c (j+1) y:ℝ) - (c j x:ℝ)| ≤ 6 := by
    have h2 := ht.close (j+1) y
    rw [pow_succ',mul_assoc,abs_sub_comm] at h2
    have h3 := ht.close j y
    rw [he] at h3
    have hh : |β⁻¹^l * (c (j+1) y:ℝ) - (β^l)^j * Y y| ≤ 3 := by
      rw [inv_pow,inv_mul_eq_div,div_sub' (by positivity),abs_div,
        abs_of_pos (by positivity : 0 < β^l),div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ hb.le (n := l)]
    linarith [abs_sub_le (β⁻¹^l * (c (j+1) y:ℝ)) ((β^l)^j * Y y) (c j x:ℝ)]
  have hh := score_compare hl (l*j) hK h1
  rw [mul_comm K] at hh
  rw [ticket,ticket,chance,P.cell_congr he,Nat.mul_succ,add_comm (l*j),score_split]
  have hx := P.cell_pos hp (c j) x
  have hy := P.cell_pos hp (c (j+1)) y
  field_simp
  rw [one_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (score_pos ..).le

end Law
end
end Astra.Square
