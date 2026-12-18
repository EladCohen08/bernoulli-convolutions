import Renyi.Energy

/-! # Practical tests on the raw letter probabilities -/
open Real MeasureTheory Finset
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {l q : ℝ}

lemma z_unmerged (l : ℝ) (hq : 1 < q) (n : ℕ) :
    ∑ u, (letters A n).wt u ^ q ≤ Z A l q n := by
  have hm : ∀ u ∈ univ, val A n l u ∈ atoms A l n :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  unfold Z
  refine sum_le_sum fun a _ => ?_
  unfold weight fiberMass
  rw [← sum_filter]
  exact sum_pow_le (fun u _ => (positive A _ u).le) hq

lemma z_letters (l : ℝ) (hq : 1 < q) :
    ∑ i, A.p i ^ q ≤ Z A l q 1 := by
  refine le_trans (le_of_eq ?_) (z_unmerged A l hq 1)
  let e : α ≃ Word α 1 := (Equiv.funUnique (Fin 1) α).symm
  rw [← e.sum_comp]
  simp [e,Tensor.Law.wt,letters]

lemma z_lt_at_one (hl : 0 < l) (hq : 1 < q) (hh : log l⁻¹ < h A l q) :
    Z A l q 1 < l^(q-1) := by
  have hd := rate_le_block A l hq 1
  rw [Nat.cast_one,one_mul,H] at hd
  have ht := (lt_div_iff₀ (sub_pos.mpr hq)).mp (hh.trans_le hd)
  rw [← log_lt_log_iff (z_pos ..) (by positivity),Real.log_rpow hl]
  rw [log_inv] at ht
  linarith

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma finite_test (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hf : HasDensityIn (law A l) q) (n : ℕ) :
    Z A l q n ≤ (l^n)^(q-1) := by
  have h := finite_obstruction A hl hu hq hf n
  rwa [R,show 1-q = -(q-1) by ring,Real.rpow_neg (pow_pos hl n).le,← div_eq_mul_inv,
    div_le_one (by positivity)] at h

theorem letter_test (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hf : HasDensityIn (law A l) q) :
    ∑ i, A.p i ^ q ≤ l^(q-1) := by
  simpa only [pow_one] using (z_letters A l hq).trans (finite_test A hl hu hq hf 1)

end
end Astra.Renyi
#print axioms Astra.Renyi.letter_test
