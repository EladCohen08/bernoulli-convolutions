import Renyi.VBill

/-! # The path family and its positive transfer operator -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
variable {k : ℝ → ℝ} {K : ℝ}

lemma weight_join (h : Suitable k K) (n m : ℕ) (F : ℤ → ℝ) (hf : ∀ z, 0 ≤ F z) :
    ∑ v ∈ nodes (n+m), weight k (n+m) v * F v ≤
      exp (4*K) * ∑ v ∈ nodes n, weight k n v * ∑ z ∈ nodes m, weight k m z * F (3^m*v + 2^n*z) := by
  rw [weighted_sum,weighted_sum]
  have he (v : ℤ) :
      ∑ z ∈ nodes m, weight k m z * F (3^m*v + 2^n*z) =
      ∑ y : Word m, wtWord k y * F (3^m*v+2^n*value y) :=
    weighted_sum k m (fun z => F (3^m*v + 2^n*z))
  simp_rw [he]
  rw [Nat.add_comm n m,← (Fin.appendEquiv (α := Letter) m n).sum_comp,Fintype.sum_prod_type,
    sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  change wtWord k (Fin.append y x) * F (value (Fin.append y x)) ≤ _
  rw [value_append,add_comm (2^n*value y)]
  exact (mul_le_mul_of_nonneg_right (h.wt_append y x) (hf _)).trans_eq (by ring)

def Suitable.family (h : Suitable k K) : Family where
  D := exp (4*K)
  one := one_le_exp (by have := h.knn; positivity)
  supp := nodes
  w := weight k
  origin n := by
    obtain ⟨hc,hb⟩ := wt_zero h n
    exact ⟨mem_image.mpr ⟨_,mem_univ _,hc⟩,by rw [← hc,weight_eq,hb]⟩
  size _ _ hv := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact value_size x
  pos _ _ _ := exp_pos _
  unit _ _ _ := exp_le_one_iff.mpr (neg_nonpos.mpr (h.bill_nn ..))
  join_le := weight_join h

def partition (k : ℝ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ x : Word n, wt k (List.ofFn x) z

lemma Suitable.total (h : Suitable k K) (n : ℕ) : h.family.total n = partition k n 0 := by
  have h0 := weighted_sum k n (fun _ => 1)
  simp only [mul_one] at h0
  exact h0

lemma part_zero (k : ℝ → ℝ) (z : ℝ) : partition k 0 z = 1 := by
  simp [partition,wt,bill,Word]

lemma part_succ (k : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    partition k (n+1) z =
      ∑ i : Letter, exp (-k (step i z)) * partition k n (step i z) := by
  rw [partition,← (Fin.consEquiv (fun _ : Fin (n+1) => Letter)).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [partition,mul_sum]
  apply sum_congr rfl
  intro w _
  change wt k (List.ofFn (Fin.cons i w)) z = _
  rw [List.ofFn_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,wt_cons]

end Path

end
end Astra.Dyad
