import Astra.ShiftVariance

/-! # The deletion identity by a finite change of variables

Whenever a coordinate is replaced, a permutation of grid origins undoes
the translation on every level. The coordinate probability changes by
the same factor at the two levels, so it disappears in the log ratio.
-/
open Finset Function Real
namespace Astra.Information
noncomputable section
open scoped Classical
variable {ι α U B : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype U]

def fiber (L : Tensor.Law ι α) (c : ((ι → α) × U) → B) (i : ι) (z : (ι → α) × U) :=
  ∑ y, if c y = c z then (if y.1 i = z.1 i then joint L y else 0) else 0

def info (L : Tensor.Law ι α) (c : ℕ → ((ι → α) × U) → B)
    (j : ℕ) (z : (ι → α) × U) :=
  log (mass (joint L) (c j) z) - log (mass (joint L) (c (j+1)) z)

variable (L : Tensor.Law ι α) (c : ℕ → ((ι → α) × U) → B)

private lemma fiber_pos [Nonempty U] (hp : ∀ i a, 0 < L.p i a)
    (j : ℕ) (i : ι) (z : (ι → α) × U) : 0 < fiber L (c j) i z := by
  apply sum_pos'
  · intro y _
    split_ifs <;> first | exact le_rfl | exact (joint_pos L hp _).le
  exact ⟨z, mem_univ _, by simpa using joint_pos L hp z⟩

lemma deletion [Nonempty U] (hp : ∀ i a, 0 < L.p i a)
    (j : ℕ) (i : ι) (z : (ι → α) × U) :
    info L c j z - increment L c j i z =
      log (fiber L (c j) i z / fiber L (c (j+1)) i z) := by
  have h j := fiber_pos L c hp j i z
  have m j := mass_pos (joint_pos L hp) (c j) z
  unfold increment
  change info L c j z - log ((fiber L (c (j+1)) i z / mass (joint L) (c (j+1)) z) /
    (fiber L (c j) i z / mass (joint L) (c j) z)) = _
  unfold info
  rw [log_div (by have := h (j+1); have := m (j+1); positivity)
      (by have := h j; have := m j; positivity),
    log_div (h _).ne' (m _).ne', log_div (h _).ne' (m _).ne', log_div (h _).ne' (h _).ne']
  ring

/-- Translating the origin restores exactly the same partition of each
slice where letter i is held fixed. -/
def Stable (c : ℕ → ((ι → α) × U) → B) : Prop :=
  ∀ (i : ι) (a b : α), ∃ e : U ≃ U, ∀ j (x y : ι → α) (u v : U), x i = a → y i = a →
    (c j (update x i b, e u) = c j (update y i b, e v) ↔ c j (x,u) = c j (y,v))

private def perm (i : ι) (a b : α) : (ι → α) ≃ (ι → α) :=
  let f := fun x : ι → α => update x i (Equiv.swap a b (x i))
  have hi : LeftInverse f f := by intro x; simp [f]
  ⟨f, f, hi, hi⟩

private theorem fiber_change (hp : ∀ i a, 0 < L.p i a)
    (j : ℕ) (i : ι) (x : ι → α) (b : α) (u : U) (e : U ≃ U)
    (he : ∀ (y : ι → α) v, y i = x i →
      (c j (update y i b, e v) = c j (update x i b, e u) ↔ c j (y,v) = c j (x,u))) :
    fiber L (c j) i (update x i b, e u) =
      L.p i b / L.p i (x i) * fiber L (c j) i (x,u) := by
  unfold fiber
  rw [mul_sum, ← ((perm i (x i) b).prodCongr e).sum_comp]
  apply sum_congr rfl
  rintro ⟨y,v⟩ _
  simp only [Equiv.prodCongr_apply, Prod.map, perm, Equiv.coe_fn_mk, update_self]
  by_cases hy : y i = x i
  · simp only [hy, Equiv.swap_apply_left, he y v hy, ite_true]
    split
    · unfold joint Tensor.Law.wt
      dsimp only
      rw [← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase univ (fun j => L.p j (y j)) (mem_univ i), update_self, hy]
      have h : ∏ j ∈ univ.erase i, L.p j (update y i b j) =
          ∏ j ∈ univ.erase i, L.p j (y j) :=
        prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
      rw [h]
      have := hp i (x i)
      field_simp
    · simp
  · have hn : Equiv.swap (x i) b (y i) ≠ b := fun h =>
      hy ((Equiv.swap (x i) b).injective (h.trans (Equiv.swap_apply_left _ _).symm))
    simp [hn, hy]

theorem shifted_bound [Nonempty U] [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (hnest : ∀ j x y, c (j+1) x = c (j+1) y → c j x = c j y)
    (h : Stable c) (n : ℕ) :
    let F := fun j x => avgU (fun u => info L c j (x,u))
    ∑ j ∈ range n, (L.sq (F j) - L.mean (F j) ^ 2) ≤
      Fintype.card ι * (2 + log (Fintype.card α)) ^ 2 := by
  apply variance_averaged L c hp hnest (info L c) _ n
  intro j i x b
  obtain ⟨e, he⟩ := h i (x i) b
  unfold residual avgU
  rw [← e.sum_comp]
  refine sum_congr rfl fun u _ => ?_
  have hc (r : ℕ) := fiber_change L c hp r i x b u e
    (fun y v h => he r y x v u h rfl)
  dsimp only
  rw [deletion L c hp, deletion L c hp, hc j, hc (j+1),
    mul_div_mul_left _ _ (div_pos (hp i b) (hp i (x i))).ne']

end
end Astra.Information
#print axioms Astra.Information.shifted_bound
