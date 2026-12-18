import Renyi.VPath

/-! # Bounded distortion along the ternary paths -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path
variable {k : ℝ → ℝ} {K : ℝ} {m n : ℕ}

structure Suitable (k : ℝ → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ k x
  zero : k 0 = 0
  period : ∀ (z : ℝ) (b : ℤ), k (z+b) = k z
  knn : 0 ≤ K
  lip : ∀ x y, |k x-k y| ≤ K * |x-y|

lemma Suitable.bill_nn (h : Suitable k K) (w : List Letter) (z : ℝ) : 0 ≤ bill k w z := by
  induction w generalizing z with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg (h.nonneg _) (ih _)

lemma Suitable.bill_lip (h : Suitable k K) (w : List Letter) (x y : ℝ) :
    |bill k w x - bill k w y| ≤ 2*K * |x-y| := by
  have hk := h.knn
  induction w generalizing x y with
  | nil => rw [bill,bill,sub_zero,abs_zero]; positivity
  | cons i w ih =>
    rw [bill,bill,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (h.lip ..) (ih ..)).trans_eq ?_)
    rw [show step i x - step i y = (2/3)*(x-y) by unfold step; ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
    ring

def wt (k : ℝ → ℝ) (w : List Letter) (z : ℝ) := exp (-bill k w z)
def wtWord (k : ℝ → ℝ) {n : ℕ} (x : Word n) := wt k (List.ofFn x) 0

lemma wt_pos (k : ℝ → ℝ) (w : List Letter) (z : ℝ) : 0 < wt k w z := exp_pos _

lemma wt_cons (k : ℝ → ℝ) (i : Letter) (w : List Letter) (z : ℝ) :
    wt k (i::w) z = exp (-k (step i z))*wt k w (step i z) := by
  rw [wt,bill,neg_add,exp_add,wt]

lemma Suitable.wt_append (h : Suitable k K) (x : Word m) (y : Word n) :
    wtWord k (Fin.append x y) ≤ exp (4*K) * (wtWord k x * wtWord k y) := by
  have he : List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
    rw [List.ofFn_add]
    simp [Fin.append_right]
  have ht := finish_range (List.ofFn x) (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2))
  have hu := h.bill_lip (List.ofFn y) (finish (List.ofFn x) 0) 0
  rw [sub_zero,abs_of_nonneg ht.1,abs_le] at hu
  unfold wtWord wt
  rw [he,bill_append,← exp_add,← exp_add,exp_le_exp]
  linarith only [hu.1,mul_le_mul_of_nonneg_left ht.2 h.knn]

def weight (k : ℝ → ℝ) (n : ℕ) (v : ℤ) := wtWord k (Function.invFun (@value n) v)
def nodes (n : ℕ) := univ.image (@value n)

lemma weight_eq (k : ℝ → ℝ) (x : Word n) : weight k n (value x) = wtWord k x := by
  rw [weight,Function.leftInverse_invFun (value_inj n) x]

lemma wt_zero (h : Suitable k K) (n : ℕ) :
    value (fun _ : Fin n => 0) = 0 ∧ wtWord k (fun _ : Fin n => 0) = 1 := by
  suffices he : ∀ w : List Letter, (∀ i ∈ w, i = 0) → code w = 0 ∧ bill k w 0 = 0 by
    obtain ⟨hc,hb⟩ := he (List.ofFn (fun _ : Fin n => 0)) (by simp)
    exact ⟨hc,by rw [wtWord,wt,hb,neg_zero,exp_zero]⟩
  intro w
  induction w with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons i w ih =>
    intro hw
    obtain ⟨hc,hb⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have he : i = 0 := hw i (by simp)
    simp [he,code,hc,bill,step,digit,hb,h.zero]

lemma weighted_sum (k : ℝ → ℝ) (n : ℕ) (F : ℤ → ℝ) :
    ∑ i ∈ nodes n, weight k n i * F i = ∑ x : Word n, wtWord k x * F (value x) := by
  rw [nodes,sum_image (value_inj n).injOn]
  exact sum_congr rfl fun x _ => by rw [weight_eq]

end Path

end
end Astra.Dyad
