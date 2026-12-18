import Renyi.VAttach
import Renyi.VPressure

/-! # A uniform bound on every translated interval -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
variable {k : ℝ → ℝ} {K : ℝ} {n : ℕ}

def arc (n : ℕ) (z : ℝ) := Icc (⌊z/(3/2)^n⌋-4) (⌊z/(3/2)^n⌋+4)
lemma arc_size (n : ℕ) (z : ℝ) : (arc n z).card = 9 := by rw [arc,Int.card_Icc]; omega

lemma arc_mem {z : ℝ} {b v r : ℤ} (hb : |(b:ℝ)-z| ≤ (3/2:ℝ)^n)
    (hv : |v| ≤ 2*3^n) (he : 2^n*b = v+3^n*r) : r ∈ arc n z := by
  let t := z/(3/2)^n
  have ht : |(b:ℝ)/(3/2)^n - t| ≤ 1 := by
    unfold t
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<(3/2)^n)]
    exact (div_le_one (by positivity)).mpr hb
  have hh : |(b:ℝ)/(3/2)^n - r| ≤ 2 := by
    have hf : (2:ℝ)^n * b = (v:ℝ)+3^n*r := by exact_mod_cast he
    rw [div_pow,div_div_eq_mul_div,mul_comm _ ((2:ℝ)^n),hf,add_div,mul_div_cancel_left₀ _
      (by positivity : (3:ℝ)^n ≠ 0),add_sub_cancel_right,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3^n),
      div_le_iff₀ (by positivity)]
    exact_mod_cast hv
  have hu := abs_le.mp ht
  have hx := abs_le.mp hh
  have hl := Int.floor_le t
  have hm := Int.lt_floor_add_one t
  rw [arc,mem_Icc]
  change ⌊t⌋-4 ≤ r ∧ r ≤ ⌊t⌋+4
  exact_mod_cast (show (⌊t⌋:ℝ)-4 ≤ r ∧ (r:ℝ) ≤ (⌊t⌋:ℝ)+4 by constructor <;> linarith)

def incidence (n : ℕ) (b v r : ℤ) := flag (2^n*b = v+3^n*r)

lemma incidence_sum (n : ℕ) (v r : ℤ) (s : Finset ℤ) :
    ∑ b ∈ s, incidence n b v r ≤ 1 := by
  unfold incidence
  by_cases h : ∃ b ∈ s, 2^n*b = v+3^n*r
  · obtain ⟨b,hb,he⟩ := h
    rw [sum_eq_single_of_mem b hb,flag_true he]
    exact fun j _ hj => flag_false (fun e => hj
      (mul_left_cancel₀ (by positivity : (2:ℤ)^n ≠ 0) (e.trans he.symm)))
  rw [sum_eq_zero (fun b hb => flag_false (fun he => h ⟨b,hb,he⟩))]
  exact zero_le_one

lemma Suitable.fit (h : Suitable k K) {z : ℝ} {b : ℤ} (hb : |(b:ℝ)-z| ≤ (3/2:ℝ)^n) :
    score (3/2) k (n+1) b ≤ ∑ r ∈ arc n z, ∑ v ∈ h.family.fibre n (-r),
      h.family.w n v * incidence n b v r := by
  obtain ⟨v,hv,r,he,hs,_⟩ := h.associate n b
  have hr := arc_mem hb (h.family.size n v hv) he
  have hf : v ∈ h.family.fibre n (-r) := by
    refine mem_filter.mpr ⟨hv,low_iff.mpr ⟨-b,?_⟩⟩
    linarith
  apply le_trans _ (single_le_sum (s := arc n z)
    (f := fun r => ∑ v ∈ h.family.fibre n (-r), h.family.w n v * incidence n b v r)
    (fun r _ => sum_nonneg fun v hv => mul_nonneg
      (h.family.pos _ _ (mem_filter.mp hv).1).le (flag_nonneg _)) hr)
  refine le_trans ?_ (single_le_sum (f := fun v => h.family.w n v * incidence n b v r)
    (fun v hv => mul_nonneg (h.family.pos _ _ (mem_filter.mp hv).1).le (flag_nonneg _)) hf)
  rw [hs,incidence,flag_true he,mul_one]
  exact le_rfl

lemma Suitable.arc_sum (h : Suitable k K) (n : ℕ) (z : ℝ) (s : Finset ℤ)
    (hs : ∀ b ∈ s, |(b:ℝ)-z| ≤ (3/2:ℝ)^n) :
    ∑ b ∈ s, score (3/2) k (n+1) b ≤ ∑ r ∈ arc n z, h.family.mass n (-r) := by
  refine (sum_le_sum fun b hb => h.fit (hs b hb)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [sum_comm]
  apply sum_le_sum
  intro v hv
  rw [← mul_sum]
  exact mul_le_of_le_one_right (h.family.pos _ _ (mem_filter.mp hv).1).le (incidence_sum n v r s)

end Path

end
end Astra.Dyad
