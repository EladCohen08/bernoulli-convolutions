import Renyi.DPermute

/-! # Quasi-multiplicative weights and their binary residues -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

structure Family where
  supp : ℕ → Finset ℤ
  w : ℕ → ℤ → ℝ
  D : ℝ
  one : 1 ≤ D
  origin : ∀ n, 0 ∈ supp n ∧ w n 0 = 1
  size : ∀ n v, v ∈ supp n → |v| ≤ 2*3^n
  pos : ∀ n v, v ∈ supp n → 0 < w n v
  unit : ∀ n v, v ∈ supp n → w n v ≤ 1
  join_le : ∀ n m (F : ℤ → ℝ), (∀ z, 0 ≤ F z) →
    ∑ v ∈ supp (n+m), w (n+m) v * F v ≤
      D * ∑ v ∈ supp n, w n v * ∑ z ∈ supp m, w m z * F (3^m*v + 2^n*z)

namespace Family
variable (W : Family)

def fibre (n : ℕ) (r : ℤ) := (W.supp n).filter (fun v => low n v = low n (3^n*r))
def mass (n : ℕ) (r : ℤ) := ∑ v ∈ W.fibre n r, W.w n v
def total (n : ℕ) := ∑ v ∈ W.supp n, W.w n v

lemma D_pos : 0 < W.D := lt_of_lt_of_le zero_lt_one W.one

lemma mass_nn (n : ℕ) (r : ℤ) : 0 ≤ W.mass n r :=
  sum_nonneg fun v hv => (W.pos n v (mem_filter.mp hv).1).le

lemma period (n : ℕ) (r : ℤ) : W.mass n (low n r) = W.mass n r := by
  simp only [mass,fibre,low_mul (low_low (le_refl n) r)]

lemma origin_le (n : ℕ) : 1 ≤ W.mass n 0 := by
  have hm : (0:ℤ) ∈ W.fibre n 0 := mem_filter.mpr ⟨(W.origin n).1,by simp⟩
  rw [← (W.origin n).2]
  exact single_le_sum (f := W.w n) (fun v hv => (W.pos n v (mem_filter.mp hv).1).le) hm

lemma mass_flag (n : ℕ) (r : ℤ) :
    W.mass n r = ∑ v ∈ W.supp n, W.w n v * flag (low n v = low n (3^n*r)) := by
  simp [mass,fibre,sum_filter,flag,mul_ite]

lemma total_bound (n : ℕ) : ∑ r ∈ bits n, W.mass n r ≤ W.total n := by
  simp_rw [W.mass_flag]
  rw [sum_comm]
  unfold total
  apply sum_le_sum
  intro v hv
  rw [← mul_sum]
  apply mul_le_of_le_one_right (W.pos _ _ hv).le
  by_cases h : ∃ r ∈ bits n, low n v = low n (3^n*r)
  · obtain ⟨r,hr,he⟩ := h
    rw [sum_eq_single_of_mem r hr,flag_true he]
    intro i hi e
    exact flag_false (fun hx => e (by
      simpa only [low_eq hi,low_eq hr] using cancel_three.mp (hx.symm.trans he)))
  rw [sum_eq_zero (fun i hi => flag_false (fun he => h ⟨i,hi,he⟩))]
  exact zero_le_one

lemma children (n m : ℕ) (r s : ℤ) :
    W.mass (n+m) (join n r s) ≤ W.D * ∑ v ∈ W.fibre n r,
      W.w n v * W.mass m (3^n*s-carry n r v) := by
  rw [W.mass_flag]
  refine (W.join_le n m (fun z => flag (low (n+m) z = low (n+m) (3^(n+m)*join n r s)))
    (fun _ => flag_nonneg _)).trans_eq ?_
  rw [fibre,sum_filter]
  apply congrArg (W.D*·)
  apply sum_congr rfl
  intro v _
  simp only [concat_low,flag_and,← mul_assoc,W.mass_flag]
  by_cases e : low n v = low n (3^n*r) <;> simp [e]

def top (n : ℕ) := (bits n).sup' ⟨_,low_mem n 0⟩ (W.mass n)

lemma le_top (n : ℕ) (r : ℤ) : W.mass n r ≤ W.top n := by
  rw [← W.period n r]
  exact le_sup' (W.mass n) (low_mem n r)

lemma top_ge (n : ℕ) : 1 ≤ W.top n := (W.origin_le n).trans (W.le_top n 0)

lemma attain (n : ℕ) : ∃ r ∈ bits n, W.top n = W.mass n r :=
  exists_mem_eq_sup' ⟨_,low_mem n 0⟩ (W.mass n)

lemma branch_max (n m : ℕ) (r s : ℤ) :
    W.mass (n+m) (join n r s) ≤ W.D * W.top m * W.mass n r := by
  refine (W.children n m r s).trans ?_
  rw [mul_assoc,mul_comm (W.top m),mass,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (W.le_top ..) (W.pos n v (mem_filter.mp hv).1).le) W.D_pos.le

lemma descend (n m : ℕ) (z : ℤ) :
    W.mass (n+m) z ≤ W.D * W.top m * W.mass n z := by
  have h := W.branch_max n m (low n z) (tail n z)
  rwa [split_int,W.period n z] at h

lemma submul_top (n m : ℕ) : W.top (n+m) ≤ W.D * (W.top n * W.top m) := by
  obtain ⟨z,_,hz⟩ := W.attain (n+m)
  rw [hz,mul_comm (W.top n),← mul_assoc]
  exact (W.descend n m z).trans (mul_le_mul_of_nonneg_left (W.le_top ..)
    (mul_nonneg W.D_pos.le (zero_le_one.trans (W.top_ge _))))

lemma avg_raw (n m : ℕ) (r : ℤ) :
    ∑ s ∈ bits m, W.mass (n+m) (join n r s) ≤ W.D * W.mass n r * W.total m := by
  refine (sum_le_sum (s := bits m) fun s _ => W.children n m r s).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc,mass,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => ?_) W.D_pos.le
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((reindex m n (carry n r v) (W.mass_nn m)
    (W.period m)).trans (W.total_bound m)) (W.pos n v (mem_filter.mp hv).1).le

end Family

end
end Astra.Dyad
