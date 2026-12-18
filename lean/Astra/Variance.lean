import Astra.Overlap

/-! # Entropy windows, §2, for rational summands

Each letter contributes fᵢ(xᵢ)/D, with a common denominator D. At
resolution q the observed cell is floor(q X). A list of nonoverlapping
windows is obtained by taking all their endpoints in order and discarding
the unwanted intervals. We charge 64 only for the selected intervals.
-/
open Function Finset Real
namespace Astra.Information
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (L : Tensor.Law ι α) (f : ι → α → ℤ) (D : ℕ)

def cellLog (q : ℕ) (u : ℤ) (x : ι → α) :=
  log (mass L.wt (fun y => cell D q (valSum f y) u) x)

def window (q : ℕ → ℕ) (j : ℕ) (x : ι → α) :=
  cellLog L f D (q j) 0 x - cellLog L f D (q (j+1)) 0 x

def variance (g : (ι → α) → ℝ) := L.sq g - L.mean g ^ 2

lemma centered (g : (ι → α) → ℝ) (a : ℝ) :
    L.sq (fun x => g x - a) = variance L g + (L.mean g - a) ^ 2 := by
  unfold variance Tensor.Law.sq Tensor.Law.mean
  simp_rw [show ∀ x, L.wt x * (g x - a) ^ 2 =
      L.wt x * g x ^ 2 - L.wt x * g x * (2*a) + L.wt x * a ^ 2 by intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, L.mass_one]
  ring

lemma variance_nonneg (g : (ι → α) → ℝ) : 0 ≤ variance L g := by
  have h := centered L g (L.mean g)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  rw [← h]
  exact sum_nonneg fun _ _ => mul_nonneg (L.wt_nonneg _) (sq_nonneg _)

private theorem sq_add_bound (g h : (ι → α) → ℝ) :
    L.sq (g + h) ≤ 2 * L.sq g + 2 * L.sq h := by
  unfold Tensor.Law.sq Tensor.Law.mean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [Pi.add_apply]
  linarith only [mul_nonneg (L.wt_nonneg x) (sq_nonneg (g x - h x))]

theorem variance_compare (g h : (ι → α) → ℝ) :
    variance L g ≤ 2 * variance L h + 2 * L.sq (g - h) := by
  have e := sq_add_bound L (fun x => h x - L.mean h) (g - h)
  rw [show (fun x => h x - L.mean h) + (g - h) = (fun x => g x - L.mean h) by
    ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring, centered, centered] at e
  linarith [sq_nonneg (L.mean g - L.mean h)]

variable [NeZero D]

lemma grid_mass (q : ℕ → ℕ) (j : ℕ) (x : ι → α) (u : ZMod D) :
    mass (joint L) (grid f q j) (x,u) =
      mass L.wt (fun y => cell D (q j) (valSum f y) u.val) x *
        (Fintype.card (ZMod D) : ℝ)⁻¹ := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single u]
  · simp [grid, joint, ite_mul]
  · intro v _ hv
    simp [grid, hv]
  · simp

def shiftMean (q : ℕ → ℕ) (j : ℕ) (x : ι → α) :=
  avgU (fun u : ZMod D => info L (grid f q) j (x,u))

private theorem grid_info (hp : ∀ i a, 0 < L.p i a) (q : ℕ → ℕ) (j : ℕ)
    (x : ι → α) (u : ZMod D) :
    info L (grid f q) j (x,u) = cellLog L f D (q j) u.val x -
      cellLog L f D (q (j+1)) u.val x := by
  have hw (y : ι → α) : 0 < L.wt y := prod_pos fun _ _ => hp _ _
  unfold info cellLog
  rw [grid_mass, grid_mass, log_mul (mass_pos hw _ _).ne' (by positivity),
    log_mul (mass_pos hw _ _).ne' (by positivity)]
  ring

private theorem window_error (hp : ∀ i a, 0 < L.p i a) (q : ℕ → ℕ) (j : ℕ) :
    L.sq (window L f D q j - shiftMean L f D q j) ≤ 32 := by
  let err := fun x (u : ZMod D) => window L f D q j x - info L (grid f q) j (x,u)
  have hw (y : ι → α) : 0 < L.wt y := prod_pos fun _ _ => hp _ _
  have hfix (u : ZMod D) : L.sq (fun x => err x u) ≤ 32 := by
    let E := fun r x => cellLog L f D r u.val x - cellLog L f D r 0 x
    have he (r : ℕ) : L.sq (E r) ≤ 8 := offset_cost hw L.mass_one (valSum f) D r u.val
    have hneg : L.sq (-(E (q j))) = L.sq (E (q j)) := by simp [Tensor.Law.sq]
    have h := sq_add_bound L (E (q (j+1))) (-(E (q j)))
    rw [show (fun x => err x u) = E (q (j+1)) + -(E (q j)) by
      ext x; simp only [err, E, Pi.add_apply, Pi.neg_apply, window, grid_info L f D hp]; ring]
    linarith only [hneg, h, he (q j), he (q (j+1))]
  have hi (x : ι → α) : (window L f D q j - shiftMean L f D q j) x =
      avgU (err x) := by
    simp only [err, avgU_sub, Pi.sub_apply, shiftMean]
    simp [avgU, ← mul_assoc]
  unfold Tensor.Law.sq Tensor.Law.mean
  simp_rw [hi]
  refine (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (avgU_sq (err x)) (L.wt_nonneg x)).trans ?_
  unfold avgU
  simp_rw [mul_sum, mul_left_comm (L.wt _) (Fintype.card (ZMod D) : ℝ)⁻¹]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hfix u) (show 0 ≤ (Fintype.card (ZMod D) : ℝ)⁻¹ by positivity)
  rw [← mul_sum] at h
  refine h.trans ?_
  simp [← mul_assoc]

/-- The variance budget over any selection of steps in a nested grid. -/
theorem variance_windows [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) (hd : ∀ j, q j ∣ q (j+1))
    (n : ℕ) (s : Finset ℕ) (hsub : s ⊆ range n) :
    ∑ j ∈ s, variance L (window L f D q j) ≤
      2 * (Fintype.card ι : ℝ) * (2 + log (Fintype.card α)) ^ 2 + 64 * (s.card : ℝ) := by
  have ha : ∑ j ∈ range n, variance L (shiftMean L f D q j) ≤
      Fintype.card ι * (2 + log (Fintype.card α)) ^ 2 :=
    averaged_grid (D := D) L hp f q hq hd n
  have hb := (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
    variance_nonneg L (shiftMean L f D q j))).trans ha
  have he (j) : variance L (window L f D q j) ≤
      2 * variance L (shiftMean L f D q j) + 64 := by
    linarith only [variance_compare L (window L f D q j) (shiftMean L f D q j),
      window_error L f D hp q j]
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith only [hb]

/-- Take all endpoints in order, selecting only intervals in the given family. -/
theorem dyadic_windows [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (t : ℕ → ℕ) (ht : Monotone t) (s : Finset ℕ) :
    ∑ j ∈ s, variance L (window L f D (fun i => 2 ^ t i) j) ≤
      2 * (Fintype.card ι : ℝ) * (2 + log (Fintype.card α)) ^ 2 + 64 * (s.card : ℝ) :=
  variance_windows L f D hp (fun i => 2 ^ t i) (fun _ => by positivity)
    (fun j => pow_dvd_pow _ (ht (Nat.le_succ j))) (s.sup id + 1) s
    (fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj)))

end
end Astra.Information
#print axioms Astra.Information.dyadic_windows
