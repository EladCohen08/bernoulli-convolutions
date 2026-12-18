import Astra.Deletion
import Mathlib.Data.ZMod.Basic

/-!
# A finite translated-grid model for rational digit sums

Use a common positive denominator D for the contributions. At resolution
q the grid cell is floor(q (X + u/D)), where u ranges over Z/DZ.
For q a power of two these are the dyadic grids in §2.
-/
open Function Finset Real
namespace Astra.Information
noncomputable section
variable {ι α : Type*} [Fintype ι] {D : ℕ} [NeZero D]

def cell (D : ℕ) (q : ℕ) (x u : ℤ) : ℤ := q * (x + u) / D
def valSum (f : ι → α → ℤ) (x : ι → α) := ∑ i, f i (x i)
def grid (f : ι → α → ℤ) (q : ℕ → ℕ) (j : ℕ) (z : (ι → α) × ZMod D) :=
  (z.2, cell D (q j) (valSum f z.1) z.2.val)

omit [NeZero D] in
theorem nested_cell (q m : ℕ) (hm : 0 < m) (x u : ℤ) :
    cell D (q * m) x u / m = cell D q x u := by
  unfold cell
  rw [Int.ediv_ediv_of_nonneg (by positivity), Nat.cast_mul, mul_comm (D : ℤ),
    show (q : ℤ) * m * (x + u) = m * (q * (x + u)) by ring,
    Int.mul_ediv_mul_of_pos _ _ (by positivity)]

omit [NeZero D] in
theorem nested_grid (f : ι → α → ℤ) (q : ℕ → ℕ)
    (hq : ∀ j, 0 < q j) (hd : ∀ j, q j ∣ q (j+1)) (j : ℕ)
    (x y : (ι → α) × ZMod D) (h : grid f q (j+1) x = grid f q (j+1) y) :
    grid f q j x = grid f q j y := by
  obtain ⟨m, hm⟩ := hd j
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by
    have := hq (j+1)
    simp [hm, h0] at this)
  simp only [grid, Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  have he := congrArg (fun z : ℤ => z / m) h.2
  simpa only [hm, nested_cell _ _ hm0] using he

variable [DecidableEq ι]

theorem shift_grid (f : ι → α → ℤ) (q : ℕ → ℕ) :
    Stable (grid (D := D) f q) := by
  intro i a b
  let δ := f i a - f i b
  let e : ZMod D ≃ ZMod D := Equiv.addRight (δ : ZMod D)
  refine ⟨e, ?_⟩
  intro j x y u v hx hy
  simp only [grid, Prod.mk.injEq, e.injective.eq_iff]
  by_cases huv : u = v
  · subst v
    have hmod : (D : ℤ) ∣ ((e u).val : ℤ) - u.val - δ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [e]
    obtain ⟨k,hk⟩ := hmod
    have heq (w : ι → α) (hw : w i = a) :
        valSum f (update w i b) + ((e u).val : ℤ) = valSum f w + u.val + D * k := by
      unfold valSum
      rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ
        (fun j => f j (w j)) (mem_univ i), update_self, hw]
      rw [sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) (g := fun j => f j (w j))
        rfl (fun j hj => by simp [(mem_erase.mp hj).1])]
      unfold δ at hk
      linarith
    have step (w : ι → α) (hw : w i = a) :
        cell D (q j) (valSum f (update w i b)) (e u).val =
          cell D (q j) (valSum f w) u.val + q j * k := by
      unfold cell
      rw [heq w hw, mul_add, show (q j : ℤ) * (D * k) = q j * k * D by ring,
        Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne D)]
    simp only [step x hx, step y hy, add_left_inj]
  simp [huv]

theorem averaged_grid [Fintype α] [Nonempty α] (L : Tensor.Law ι α)
    (hp : ∀ i a, 0 < L.p i a) (f : ι → α → ℤ) (q : ℕ → ℕ)
    (hq : ∀ j, 0 < q j) (hd : ∀ j, q j ∣ q (j+1)) (n : ℕ) :
    let F := fun j x => avgU (fun u => info L (grid (D := D) f q) j (x,u))
    ∑ j ∈ range n, (L.sq (F j) - L.mean (F j) ^ 2) ≤
      Fintype.card ι * (2 + log (Fintype.card α)) ^ 2 :=
  shifted_bound L _ hp (nested_grid f q hq hd) (shift_grid f q) n

end
end Astra.Information
#print axioms Astra.Information.averaged_grid
