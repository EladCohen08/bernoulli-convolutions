import Renyi.SqInflate
import Renyi.SqGibbs

/-! # Sampled Fourier weights and local sums -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def frame (R : ℝ) : Finset ℤ := Icc (-⌊R⌋) ⌊R⌋
lemma frame_mem {R : ℝ} {i : ℤ} : i ∈ frame R ↔ |(i:ℝ)| ≤ R := by
  rw [frame,mem_Icc,← abs_le,← Int.cast_abs,Int.le_floor]

def score (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (t : ℝ) := exp (-charge β k n t)

def mass (β : ℝ) (k : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ frame (β^n), score β k n j

/-- All translated intervals satisfy the same upper bound. -/
def Local (β : ℝ) (k : ℝ → ℝ) (U : ℝ) :=
  ∀ (n : ℕ) (z : ℝ) (s : Finset ℤ), (∀ j ∈ s, |(j:ℝ)-z| ≤ β^n) →
    ∑ j ∈ s, score β k n j ≤ U * mass β k n

def Gentle (β : ℝ) (k : ℝ → ℝ) (L : ℝ) :=
  ∀ (n : ℕ) (x y : ℝ), |charge β k n x - charge β k n y| ≤ L * |x-y|

def Subexp (β : ℝ) (k : ℝ → ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ J : ℝ, ∀ n : ℕ, log (mass β k n) ≤ η * n + J

variable {β R L : ℝ} {k : ℝ → ℝ}

lemma score_pos (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (x : ℝ) : 0 < score β k n x := exp_pos _
lemma score_log (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    log (score β k n x) = -charge β k n x := log_exp _

lemma score_one (hz : k 0 = 0) (β : ℝ) (n : ℕ) : score β k n 0 = 1 := by
  simp [score,charge,hz]

lemma score_le_one (hn : ∀ x, 0 ≤ k x) (β : ℝ) (n : ℕ) (x : ℝ) :
    score β k n x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => hn _))

lemma score_anti (hn : ∀ x, 0 ≤ k x) (β : ℝ) (x : ℝ) :
    Antitone (fun n => score β k n x) := by
  intro i j he
  exact exp_le_exp.mpr (neg_le_neg (sum_le_sum_of_subset_of_nonneg
    (range_mono he) (fun _ _ _ => hn _)))

lemma charge_split (β : ℝ) (k : ℝ → ℝ) (m n : ℕ) (x : ℝ) :
    charge β k (m+n) x = charge β k m x + charge β k n (β⁻¹^m*x) := by
  unfold charge
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add,mul_comm (β⁻¹^m),mul_assoc]

lemma score_split (β : ℝ) (k : ℝ → ℝ) (m n : ℕ) (x : ℝ) :
    score β k (m+n) x = score β k m x * score β k n (β⁻¹^m*x) := by
  rw [score,charge_split,neg_add,exp_add]
  rfl

lemma score_compare (hl : Gentle β k L) (n : ℕ) {x y D : ℝ} (hL : 0 ≤ L)
    (hd : |x-y| ≤ D) :
    score β k n x ≤ exp (L*D) * score β k n y := by
  unfold score
  rw [← exp_add,exp_le_exp]
  linarith only [(abs_le.mp (hl n x y)).1,mul_le_mul_of_nonneg_left hd hL]

lemma frame_zero (hR : 0 ≤ R) : (0:ℤ) ∈ frame R := frame_mem.mpr (by simpa using hR)

lemma frame_card (hR : 0 ≤ R) : ((frame R).card:ℝ) ≤ 2*R + 1 := by
  rw [frame,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    have := Int.floor_nonneg.mpr hR
    omega)]
  push_cast
  linarith [Int.floor_le R]

lemma mass_pos (hb : 0 < β) (k : ℝ → ℝ) (n : ℕ) : 0 < mass β k n :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,frame_zero (by positivity)⟩

lemma mass_one (hb : 0 < β) (hz : k 0 = 0) (n : ℕ) : 1 ≤ mass β k n := by
  have h := single_le_sum (f := fun j : ℤ => score β k n j) (fun _ _ => (exp_pos _).le)
    (frame_zero (show 0 ≤ β^n by positivity))
  rw [Int.cast_zero,score_one hz] at h
  exact h

lemma mass_le (hb : 0 < β) (hn : ∀ x, 0 ≤ k x) (n : ℕ) :
    mass β k n ≤ 2 * β^n + 1 := by
  apply (sum_le_sum (s := frame (β^n)) fun j _ => score_le_one hn β n j).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact frame_card (by positivity)

lemma mass_zero (β : ℝ) (k : ℝ → ℝ) : mass β k 0 = 3 := by
  unfold mass
  simp [score,charge,frame,Int.card_Icc]

lemma gentle_of_lip (hb : 1 < β) (hc : 0 ≤ L)
    (hl : ∀ x y, |k x-k y| ≤ L * |x-y|) :
    Gentle β k (L/(1-β⁻¹)) := by
  have h0 : 0 < β := by linarith
  have hi : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  intro n x y
  unfold charge
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ i ∈ range n, β⁻¹^i ≤ (1-β⁻¹)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hi)]
    rw [show (β⁻¹^n-1)/(β⁻¹-1) = (1-β⁻¹^n)/(1-β⁻¹) by
          rw [← neg_div_neg_eq]; ring_nf,div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hi.le))
      (sub_le_self _ (by positivity))
  refine (sum_le_sum (g := fun i => L * (β⁻¹^i * |x-y|)) fun i _ => ?_).trans ?_
  · simpa [← mul_sub,abs_mul,abs_of_pos h0] using hl (β⁻¹^i*x) (β⁻¹^i*y)
  rw [← mul_sum,← sum_mul,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hc

end
end Astra.Square
