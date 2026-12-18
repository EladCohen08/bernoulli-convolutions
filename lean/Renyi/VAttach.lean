import Renyi.VBill

/-! # Lifting an integer to a ternary path with a prescribed binary residue -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
variable {k : ℝ → ℝ} {K : ℝ}

lemma choose_digit (b : ℤ) : ∃ i : Letter, ∃ d : ℤ, 2*b = digit i + 3*d := by
  let r := 2*b % 3
  have hr : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨⟨r.toNat,by omega⟩,2*b/3,?_⟩
  rw [digit]
  simp only [Int.toNat_of_nonneg hr.1]
  exact (Int.emod_add_mul_ediv _ _).symm

lemma charge_shift (k : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    charge (3/2) k (n+1) x = k x + charge (3/2) k n ((3/2:ℝ)⁻¹*x) := by
  rw [charge,sum_range_succ',pow_zero,one_mul,add_comm,charge]
  apply congrArg (k x + ·)
  exact sum_congr rfl fun i _ => by rw [pow_succ,mul_assoc]

lemma Suitable.path (h : Suitable k K) (n : ℕ) (z : ℝ) (b : ℤ) :
    ∃ w : List Letter, ∃ r : ℤ, w.length = n ∧
      (3/2:ℝ)⁻¹^n*(z+b) = finish w z + r ∧
      charge (3/2) k n ((3/2:ℝ)⁻¹*(z+b)) = bill k w z := by
  induction n generalizing z b with
  | zero => exact ⟨[],b,rfl,by simp [finish],by simp [bill,charge]⟩
  | succ n ih =>
    obtain ⟨i,d,hd⟩ := choose_digit b
    have he : (3/2:ℝ)⁻¹*(z+b) = step i z + d := by
      have hv : 2*(b:ℝ) = digit i + 3*(d:ℝ) := by exact_mod_cast hd
      unfold step
      norm_num
      linarith
    obtain ⟨w,r,hl,hf,hc⟩ := ih (step i z) d
    refine ⟨i::w,r,by simp [hl],?_,?_⟩
    · rw [pow_succ,mul_assoc,he,hf,finish]
    rw [charge_shift,he,hc,h.period,bill]

lemma Suitable.associate (h : Suitable k K) (n : ℕ) (b : ℤ) :
    ∃ v ∈ nodes n, ∃ r : ℤ, 2^n*b = v+3^n*r ∧
      score (3/2) k (n+1) b = weight k n v ∧ 0 ≤ v := by
  obtain ⟨w,r,hl,hf,hc⟩ := h.path n 0 b
  let x : Word n := fun i => w.get (Fin.cast hl.symm i)
  have he : List.ofFn x = w := by
    subst n
    exact List.ofFn_get w
  have ht := terminal w 0
  rw [hl,mul_zero,zero_add] at ht
  rw [zero_add,show (3/2:ℝ)⁻¹ = 2/3 by norm_num,div_pow,div_mul_eq_mul_div] at hf
  have hh := (div_eq_iff (by positivity : (3:ℝ)^n ≠ 0)).mp hf
  refine ⟨value x,mem_image_of_mem _ (mem_univ x),r,?_,?_,?_⟩
  · have hx : (2:ℝ)^n*b = (code w:ℝ) + 3^n*r := by linarith
    rw [value,he]
    exact_mod_cast hx
  · rw [score,charge_shift,show k b = 0 by simpa [h.zero] using h.period 0 b,
      zero_add,weight_eq,wtWord,he,wt]
    rw [zero_add] at hc
    rw [hc]
  rw [value,he]
  have hu := (finish_range w (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2))).1
  exact_mod_cast (show (0:ℝ) ≤ code w by rw [← ht]; positivity)

end Path

end
end Astra.Dyad
