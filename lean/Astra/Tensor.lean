import Mathlib.Tactic

/-! # Variance of a function of independent finite letters

The comparator for coordinate i may be any function ignoring that
coordinate. This version of variance tensorization is used in §2.
-/
open Finset Function
namespace Astra.Tensor
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

structure Law (ι α : Type*) [Fintype α] where
  p : ι → α → ℝ
  nonneg : ∀ i b, 0 ≤ p i b
  total : ∀ i, ∑ b, p i b = 1

namespace Law
variable (L : Law ι α)

def wt (x : ι → α) := ∏ i, L.p i (x i)
def mean (f : (ι → α) → ℝ) := ∑ x, L.wt x * f x
def sq (f : (ι → α) → ℝ) := L.mean fun x => f x ^ 2
def avg (i : ι) (f : (ι → α) → ℝ) (x : ι → α) :=
  ∑ b, L.p i b * f (update x i b)

omit [Fintype ι] [DecidableEq ι] in
lemma average_square (i : ι) (f : α → ℝ) :
    (∑ b, L.p i b * f b) ^ 2 ≤ ∑ b, L.p i b * f b ^ 2 := by
  let m := ∑ b, L.p i b * f b
  have h := sum_nonneg (s := univ) fun b _ =>
    mul_nonneg (L.nonneg i b) (sq_nonneg (f b - m))
  simp_rw [show ∀ b, L.p i b * (f b - m) ^ 2 = L.p i b * f b ^ 2 -
    L.p i b * f b * (2 * m) + L.p i b * m ^ 2 by intro b; ring] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, L.total] at h
  change m ^ 2 ≤ _
  change 0 ≤ _ - m * (2 * m) + 1 * m ^ 2 at h
  linarith

omit [DecidableEq ι] in
lemma wt_nonneg (x : ι → α) : 0 ≤ L.wt x := prod_nonneg fun i _ => L.nonneg i (x i)

lemma mass_one : ∑ x, L.wt x = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (κ := fun _ => α) L.p]
  simp [L.total]

private def exchange (i : ι) : ((ι → α) × α) ≃ ((ι → α) × α) :=
  let e := fun z : (ι → α) × α => (update z.1 i z.2, z.1 i)
  have he : LeftInverse e e := by rintro ⟨x,b⟩; simp [e]
  ⟨e, e, he, he⟩

theorem mean_avg (i : ι) (f : (ι → α) → ℝ) : L.mean (L.avg i f) = L.mean f := by
  have hw (x : ι → α) (b : α) : L.wt (update x i b) * L.p i (x i) =
      L.wt x * L.p i b := by
    unfold wt
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
      (fun j => L.p j (x j)) (mem_univ i), update_self]
    have h : ∏ j ∈ univ.erase i, L.p j (update x i b j) =
        ∏ j ∈ univ.erase i, L.p j (x j) := by
      exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    rw [h]; ring
  have h := (exchange (α := α) i).sum_comp
    (fun z => L.wt z.1 * L.p i z.2 * f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change ∑ x, ∑ b, L.wt (update x i b) * L.p i (x i) * f (update x i b) =
    ∑ x, ∑ b, L.wt x * L.p i b * f x at h
  simp_rw [hw] at h
  simp only [← sum_mul, ← mul_sum, L.total, mul_one] at h
  unfold mean avg
  simp_rw [mul_sum, ← mul_assoc]
  exact h

theorem contraction (i : ι) (f g : (ι → α) → ℝ) :
    L.sq (L.avg i f - L.avg i g) ≤ L.sq (f - g) := by
  unfold sq
  rw [← L.mean_avg i (fun x => (f - g) x ^ 2)]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (L.wt_nonneg x)
  simp only [Pi.sub_apply, avg, ← sum_sub_distrib, ← mul_sub]
  exact L.average_square i (fun b => f (update x i b) - g (update x i b))

theorem drop (i : ι) (f g : (ι → α) → ℝ)
    (hg : ∀ x b, g (update x i b) = g x) :
    L.sq f ≤ L.sq (f - g) + L.sq (L.avg i f) := by
  unfold sq
  rw [← L.mean_avg i (fun x => f x ^ 2), ← L.mean_avg i (fun x => (f-g) x ^ 2)]
  unfold mean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (L.wt_nonneg x)
  have h : L.avg i (fun y => (f - g) y ^ 2) x =
      L.avg i (fun y => f y ^ 2) x - L.avg i f x * (2 * g x) + g x ^ 2 := by
    simp only [avg, Pi.sub_apply, hg]
    simp_rw [show ∀ b, L.p i b * (f (update x i b) - g x) ^ 2 =
      L.p i b * f (update x i b) ^ 2 - L.p i b * f (update x i b) * (2 * g x) +
        L.p i b * g x ^ 2 by intro b; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, L.total, one_mul]
  rw [h]
  linarith [sq_nonneg (L.avg i f x - g x)]

private theorem tensor_aux (s : Finset ι) (f : (ι → α) → ℝ) (g : ι → (ι → α) → ℝ)
    (hf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y)
    (hg : ∀ i ∈ s, ∀ x b, g i (update x i b) = g i x) :
    L.sq f - (L.mean f) ^ 2 ≤ ∑ i ∈ s, L.sq (f - g i) := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    have he (x) : L.mean f = f x := by
      unfold mean
      calc
        _ = ∑ y, L.wt y * f x := sum_congr rfl fun y _ =>
          congrArg _ (hf y x (by simp))
        _ = _ := by rw [← sum_mul, L.mass_one, one_mul]
    have e : L.sq f = L.mean f ^ 2 := by
      unfold sq
      change ∑ y, L.wt y * f y ^ 2 = _
      conv_lhs => arg 2; ext y; rw [← he y]
      rw [← sum_mul, L.mass_one, one_mul]
    rw [e, sub_self, sum_empty]
  | @insert i s hi ih =>
    have hdep (x y) (he : ∀ j ∈ s, x j = y j) : L.avg i f x = L.avg i f y := by
      unfold avg
      apply sum_congr rfl
      intro b _
      refine congrArg _ (hf _ _ ?_)
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hn : j ≠ i := by rintro rfl; contradiction
        simp [hn, he j hj]
    have hcomp (j) (hj : j ∈ s) (x b) :
        L.avg i (g j) (update x j b) = L.avg i (g j) x := by
      have hn : j ≠ i := by rintro rfl; contradiction
      unfold avg
      apply sum_congr rfl
      intro a _
      rw [update_comm hn, hg j (mem_insert_of_mem hj)]
    have h := ih _ (fun j => L.avg i (g j)) hdep hcomp
    rw [L.mean_avg] at h
    have hsum := h.trans (sum_le_sum (fun j _ => L.contraction i f (g j)))
    have hdrop := L.drop i f (g i) (hg i (mem_insert_self i s))
    rw [sum_insert hi]
    linarith only [hsum, hdrop]

/-- Efron–Stein in the form with arbitrary coordinate-deletion comparators. -/
theorem variance_le (f : (ι → α) → ℝ) (g : ι → (ι → α) → ℝ)
    (hg : ∀ i x b, g i (update x i b) = g i x) :
    L.sq f - (L.mean f) ^ 2 ≤ ∑ i, L.sq (f - g i) :=
  L.tensor_aux univ f g (fun _ _ h => congrArg f (funext fun j => h j (mem_univ _)))
    fun i _ => hg i

end Law
end
end Astra.Tensor
#print axioms Astra.Tensor.Law.variance_le
