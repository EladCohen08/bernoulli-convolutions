import Astra.Variance

/-! # Variance of disjoint information windows for real random sums

Round every summand upwards with a common denominator. At a fixed
finite family of levels the cells agree exactly for every sufficiently
large denominator, including when the sum lands on a cell boundary.
-/
open Filter Finset Real
namespace Astra.Information
noncomputable section

variable {ι α : Type*} [Fintype ι] (f : ι → α → ℝ)

def upperApprox (D : ℕ) (i : ι) (a : α) := ⌈D * f i a⌉

theorem preserve_cell (x : ι → α) (q : ℕ) :
    ∀ᶠ D : ℕ in atTop, cell D q (valSum (upperApprox f D) x) 0 =
      ⌊(q : ℝ) * ∑ i, f i (x i)⌋ := by
  let X := ∑ i, f i (x i)
  let z := ⌊(q : ℝ) * X⌋
  have hz : (q : ℝ) * X < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hgap := sub_pos.mpr hz
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((q : ℝ) * Fintype.card ι / ((z : ℝ) + 1 - q * X)))] with D hd h
  have hD : (0 : ℝ) < D := by positivity
  have hlo : D * X ≤ (valSum (upperApprox f D) x : ℝ) := by
    unfold X valSum upperApprox
    rw [mul_sum, Int.cast_sum]
    exact sum_le_sum fun i _ => Int.le_ceil _
  have hhi : (valSum (upperApprox f D) x : ℝ) ≤ D * X + Fintype.card ι := by
    unfold X valSum upperApprox
    rw [mul_sum, Int.cast_sum]
    have hu := sum_le_sum (s := univ) fun i _ => (Int.ceil_lt_add_one (D * f i (x i))).le
    simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using hu
  have hc : cell D q (valSum (upperApprox f D) x) 0 =
      ⌊((q : ℝ) * valSum (upperApprox f D) x) / D⌋ := by
    rw [Int.floor_div_natCast, ← Int.cast_natCast, ← Int.cast_mul, Int.floor_intCast]
    simp [cell]
  rw [hc, Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_right (Int.floor_le ((q : ℝ) * X)) hD.le]
  · rw [div_lt_iff₀ hD]
    change _ < ((z : ℝ) + 1) * D
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) q),
      (div_lt_iff₀ hgap).mp h]

variable [DecidableEq ι] [Fintype α] (L : Tensor.Law ι α)

def informationAt (t : ℕ) (x : ι → α) : ℝ :=
  -log (mass L.wt (fun y => ⌊(2 : ℝ)^t * ∑ i, f i (y i)⌋) x)

/-- Lemma 1 of real-windows.tex. The sorted endpoint list can contain
    gaps and repeated endpoints. Select the windows to charge via s. -/
theorem real_windows [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (t : ℕ → ℕ) (ht : Monotone t) (s : Finset ℕ) :
    ∑ j ∈ s, variance L (informationAt f L (t (j+1)) - informationAt f L (t j)) ≤
      2 * (Fintype.card ι : ℝ) * (2 + log (Fintype.card α)) ^ 2 + 64 * (s.card : ℝ) := by
  let ends := s ∪ s.image Nat.succ
  have he : ∀ᶠ D : ℕ in atTop, ∀ j ∈ ends, ∀ x : ι → α,
      cell D (2 ^ t j) (valSum (upperApprox f D) x) 0 =
        ⌊(2 : ℝ) ^ t j * ∑ i, f i (x i)⌋ := by
    apply (eventually_all_finite ends.finite_toSet).mpr
    intro j _
    apply eventually_all.mpr
    intro x
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using preserve_cell f x (2 ^ t j)
  obtain ⟨D,hD,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  have : NeZero D := ⟨hD.ne'⟩
  have heq (j) (hj : j ∈ ends) (x) :
      informationAt f L (t j) x = -cellLog L (upperApprox f D) D (2 ^ t j) 0 x := by
    simp only [informationAt, cellLog, h j hj]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (dyadic_windows L (upperApprox f D) D hp t ht s)
  intro j hj
  apply congrArg (variance L)
  ext x
  rw [Pi.sub_apply, heq j (mem_union_left _ hj),
    heq (j+1) (mem_union_right _ (mem_image_of_mem Nat.succ hj)), window]
  ring

end
end Astra.Information
#print axioms Astra.Information.real_windows
