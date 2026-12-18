import Astra.ScaleSum

/-! # Uniform control over a range of scales

The maximum is taken at each spatial location separately. Exceptional
measures may be different at every scale. Only their sum enters the bound.
-/
open MeasureTheory Real Finset
namespace Astra.Information
noncomputable section

def cost (A : ℝ) := 2*A^3 * (2*π*(1+A))

lemma average_const_mul (x r a : ℝ) (f : ℝ → ℝ) :
    averageAt x r (fun y => a*f y) = a * averageAt x r f := by
  unfold averageAt
  simp_rw [mul_left_comm (bell _) a, integral_const_mul]

variable {F : TestLaw} {H : ℕ → TestLaw} {L : ℕ} {M E C r A : ℝ}

theorem BandFamily.compare (h : BandFamily F H r L M E C) (hr : 0 < r)
    (ha : 1 ≤ A) (he : ∀ x, bell x ≤ 2 * A^3 * (∫ y, bell y * phi (x-A*y)))
    {i : ℕ} (hi : i ≤ L) (x : ℝ) :
    smear F bell (scale r i) x ≤ cost A * (M * smear F bell (scale r L) x +
      ∑ j ∈ Ico i L, (E * smear F bell (scale r (j+1)) x +
        C * smear (H j) bell (scale r (j+1)) x)) := by
  let R := A * scale r i
  have hA : 0 < A := by linarith
  have hR : 0 < R := mul_pos hA (scale_pos hr _)
  have hsub (j) (hj : i ≤ j) : R ≤ A * scale r j :=
    mul_le_mul_of_nonneg_left (scale_mono hr hj) hA.le
  have hu (j) (hj : j ∈ Ico i L) := h.residual j (mem_Ico.mp hj).2
  have hf (j) := (smear_integral h.base bell_int (scale_pos hr j)).1
  have hh (j) (hj : j ∈ Ico i L) := (smear_integral (hu j hj) bell_int (scale_pos hr (j+1))).1
  refine (average_lower h.base ha he (scale_pos hr i) x).trans ?_
  unfold cost
  rw [mul_assoc (2*A^3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (average_mono_sum (Ico i L)
    (smear_integral h.base phi_int (scale_pos hr i)).1
    ((hf L).const_mul M) (u := fun j y => E * smear F bell (scale r (j+1)) y +
      C * smear (H j) bell (scale r (j+1)) y)
    (fun j hj => ((hf _).const_mul E).add ((hh j hj).const_mul C)) (h.telescope hr hi) x hR) ?_
  rw [mul_add (2*π*(1+A)),mul_sum,average_const_mul]
  refine add_le_add ?_ (sum_le_sum fun j hj => ?_)
  · rw [mul_left_comm _ M]
    exact mul_le_mul_of_nonneg_left (average_upper h.base hR (scale_pos hr L) (hsub L hi) x) h.mpos
  have hsub' := hsub (j+1) ((mem_Ico.mp hj).1.trans (Nat.le_succ j))
  rw [average_linear (hf _) (hh j hj) x hR,mul_add (2*π*(1+A)),mul_left_comm _ E,
    mul_left_comm (2*π*(1+A)) C]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (average_upper h.base hR (scale_pos hr _) hsub' x) h.epos)
    (mul_le_mul_of_nonneg_left (average_upper (hu j hj) hR (scale_pos hr _) hsub' x) h.cpos)

theorem BandFamily.maximum (h : BandFamily F H r L M E C) (hr : 0 < r)
    (ha : 1 ≤ A) (he : ∀ x, bell x ≤ 2 * A^3 * (∫ y, bell y * phi (x-A*y)))
    (hsmall : cost A * E * L ≤ 1/2) (x : ℝ) :
    smear F bell r x ≤ 2 * cost A * (M * smear F bell (scale r L) x +
      C * ∑ j ∈ range L, smear (H j) bell (scale r (j+1)) x) := by
  let f := fun i => smear F bell (scale r i) x
  let g := fun i => smear (H i) bell (scale r (i+1)) x
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range (L+1)) f
    (nonempty_range_iff.mpr (by omega))
  have hfi : 0 ≤ f i := smear_pos h.base (scale_pos hr _) _
  have h0 : smear F bell r x ≤ f i := by simpa [f,scale] using hmax 0 (by simp)
  have hiL : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : 0 ≤ cost A := by
    have : 0 < A := by linarith
    unfold cost
    positivity
  have hsub : Ico i L ⊆ range L := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have hbound : (∑ j ∈ Ico i L, (E * f (j+1) + C * g j)) ≤
      L * (E * f i) + C * ∑ j ∈ range L, g j := by
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun j => E * f (j+1) + C * g j)
      hsub (fun j hj _ => add_nonneg (mul_nonneg h.epos (smear_pos h.base (scale_pos hr _) _))
        (mul_nonneg h.cpos (smear_pos (h.residual j (mem_range.mp hj)) (scale_pos hr _) _)))
    refine hs.trans ?_
    rw [sum_add_distrib, ← mul_sum (range L) g C]
    apply add_le_add_left
    have hb := sum_le_card_nsmul (range L) (fun j => E * f (j+1)) (E*f i)
      (fun j hj => mul_le_mul_of_nonneg_left
        (hmax (j+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)))) h.epos)
    simpa using hb
  have hh := (h.compare hr ha he hiL x).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) hc)
  change _ ≤ 2 * cost A * (M * f L + C * ∑ j ∈ range L, g j)
  linarith only [h0,hh,mul_le_mul_of_nonneg_right hsmall hfi]

end
end Astra.Information
#print axioms Astra.Information.BandFamily.maximum
