import Astra.Posterior
import Astra.Tensor

/-! # Variance after averaging the grid origin

Treat the origin as an additional finite uniform observation. For a fixed
coordinate, the residual after subtracting its log posterior increment
must have the same average when that coordinate changes.
-/
open Finset Function Real
namespace Astra.Information
noncomputable section

variable {ι α U B : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype U] [Nonempty U]

def avgU (f : U → ℝ) : ℝ := ∑ u, (Fintype.card U : ℝ)⁻¹ * f u

lemma avgU_sq (f : U → ℝ) : avgU f ^ 2 ≤ avgU (fun u => f u ^ 2) := by
  let L : Tensor.Law Unit U :=
    ⟨fun _ _ => (Fintype.card U : ℝ)⁻¹, fun _ _ => by positivity,
      fun _ => by simp [Fintype.card_ne_zero]⟩
  exact L.average_square () f

omit [Nonempty U] in
lemma avgU_sub (f g : U → ℝ) : avgU (fun u => f u - g u) = avgU f - avgU g := by
  simp [avgU, mul_sub, sum_sub_distrib]

variable (L : Tensor.Law ι α)

def joint (z : (ι → α) × U) := L.wt z.1 * (Fintype.card U : ℝ)⁻¹

omit [Nonempty U] in
theorem joint_mean (f : ((ι → α) × U) → ℝ) :
    ∑ z, joint L z * f z = L.mean (fun x => avgU fun u => f (x,u)) := by
  rw [Fintype.sum_prod_type]
  simp only [joint, Tensor.Law.mean, avgU, mul_sum, mul_assoc]

lemma joint_total : ∑ z : (ι → α) × U, joint L z = 1 := by
  simpa [Tensor.Law.mean, avgU, Fintype.card_ne_zero, L.mass_one] using
    joint_mean L (fun _ : (ι → α) × U => 1)

omit [DecidableEq ι] in
lemma joint_pos (hp : ∀ i a, 0 < L.p i a) (z : (ι → α) × U) :
    0 < joint L z :=
  mul_pos (prod_pos fun _ _ => hp _ _) (by positivity)

variable (c : ℕ → ((ι → α) × U) → B)

def increment (j : ℕ) (i : ι) (z : (ι → α) × U) :=
  log (post (joint L) (c (j+1)) (fun w => w.1 i) z (z.1 i) /
       post (joint L) (c j) (fun w => w.1 i) z (z.1 i))

def residual (I : ℕ → ((ι → α) × U) → ℝ) (j : ℕ) (i : ι) (x : ι → α) :=
  avgU (fun u => I j (x,u) - increment L c j i (x,u))

/-- A bound independent of both the number of levels and the number of
origins. All remaining geometric input is in the deletion identity. -/
theorem variance_averaged [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (hnest : ∀ j x y, c (j+1) x = c (j+1) y → c j x = c j y)
    (I : ℕ → ((ι → α) × U) → ℝ)
    (hdel : ∀ j i x b, residual L c I j i (update x i b) = residual L c I j i x)
    (n : ℕ) :
    let F := fun j x => avgU (fun u => I j (x,u))
    ∑ j ∈ range n, (L.sq (F j) - L.mean (F j) ^ 2) ≤
      Fintype.card ι * (2 + log (Fintype.card α)) ^ 2 := by
  intro F
  have hi (i : ι) : ∑ j ∈ range n, L.sq (F j - residual L c I j i) ≤
      (2 + log (Fintype.card α)) ^ 2 := by
    refine le_trans ?_ (sampled_budget (joint_pos L hp) (joint_total L) c
      (fun w => w.1 i) hnest n)
    apply sum_le_sum
    intro j _
    change _ ≤ ∑ z, joint L z * increment L c j i z ^ 2
    rw [joint_mean L (fun z => increment L c j i z ^ 2)]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (L.wt_nonneg x)
    simp only [F, residual, Pi.sub_apply, avgU_sub, sub_sub_cancel]
    exact avgU_sq (fun u => increment L c j i (x,u))
  refine (sum_le_sum (s := range n) (fun j _ =>
    L.variance_le (F j) (residual L c I j) (hdel j))).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun i _ => hi i)

end
end Astra.Information
#print axioms Astra.Information.variance_averaged
