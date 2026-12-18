import Renyi.OMark

/-! # The zero-delay part of a block -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω : Type} [Fintype Ω] {q B r : ℝ} {K : ℕ}

def digit (B : ℝ) (X : Ω → ℝ) (x : Ω) := ⌊B*X x⌋

lemma pile_batch (P : Law Ω) (F : Ω → ℝ) (c : Ω → ℤ) :
    pile (fun x => P.w x * F x) c = batch P c F := by
  ext i
  simp only [pile,sum_filter,batch,Law.E,flag,mul_ite,mul_one,mul_zero]

lemma point (hq : 1 < q) (u : ℤ) : Budget q (fun v => flag (u=v)) 1 := by
  intro s
  change ∑ v ∈ s, flag (u=v)^q ≤ 1
  by_cases h : u ∈ s
  · rw [sum_eq_single_of_mem u h,flag_true rfl,one_rpow]
    exact fun v _ hv => by rw [flag_false (Ne.symm hv),zero_rpow (by linarith : q ≠ 0)]
  rw [sum_eq_zero]
  · norm_num
  exact fun v hv => by rw [flag_false (show u ≠ v from by aesop),zero_rpow (by linarith : q ≠ 0)]

omit [Fintype Ω] in
lemma digit_label (B : ℝ) (X : Ω → ℝ) (x : Ω) :
    |(label B X 0 x:ℝ) - 128 * digit B X x| ≤ 130 := by
  simp only [label,Nat.zero_add,pow_one,digit]
  have h1 := abs_le.mp (round_err (B*X x))
  have h2 := abs_le.mp (round_err (128*(B*X x)))
  rw [abs_le]
  constructor <;> linarith

theorem now_bound (P : Law Ω) (X : Ω → ℝ) (J : Finset ℕ) (hr : 0 < r) (hq : 1 < q) (K : ℕ) :
    Budget q (batch P (digit B X) (fun x => flag (marked P B X J r K 0 x)))
      (261^(q-1) * ((r^K)⁻¹ ^ (q-1) * en P X q)) := by
  let T := marked P B X J r K 0
  let F := fun x => flag (T x)
  have he (x) (h : T x) : P.cell (label B X 0) x ≤ (r^K)⁻¹ * P.cell X x := by
    rw [le_inv_mul_iff₀ (by positivity : 0 < r^K)]
    simpa only [T,marked,ite_true] using h
  have hh := marked_energy P hq (by positivity) _ _ _ he
  rw [← pile_batch] at hh
  have ho (x) (v) (h : flag (digit B X x = v) ≠ 0) :
      |(label B X 0 x:ℝ) - 128*(v:ℝ)| ≤ 130 := by
    have hv : digit B X x = v := by by_contra hn; exact h (flag_false hn)
    rw [← hv]; exact digit_label ..
  have hu := rows hq (fun x => mul_nonneg (P.pos x) (flag_nonneg (T x))) hh
    (K := fun x v => flag (digit B X x = v)) (fun _ _ => flag_nonneg _) zero_le_one
    (fun _ => point hq _) (z := fun v => 128*v) (by norm_num : (0:ℝ) ≤ 130) ho
  rw [show (2*130+1:ℝ) = 261 by norm_num,mul_one] at hu
  simp only [mul_assoc] at hu
  exact hu

end
end Astra.Orders
