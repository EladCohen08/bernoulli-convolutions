import Astra.Question

/-!
# Decay inherited by roots

Grouping factors by their residue class modulo k gives a closed formula for
the transform at all bases with a^k = 2, including nonintegral a.
-/

open Finset Real Filter MeasureTheory
namespace Astra

private theorem split_blocks (f : ℕ → ℝ) (k n : ℕ) :
    ∏ i ∈ range (k * n), f i =
      ∏ r ∈ range k, ∏ j ∈ range n, f (k * j + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, prod_range_add, ih, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (prod_range_succ _ _).symm

theorem split_amplitude {a : ℝ} (ha : 1 < a) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    amplitude a t = ∏ r ∈ range k, amplitude (a ^ k) (t / a ^ r) := by
  have h : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hl := (amplitude_product ha t).tendsto_prod_nat.comp h
  have hr := tendsto_finsetProd (f := fun r n =>
    ∏ j ∈ range n, factor (t / a ^ r / (a ^ k) ^ j)) (range k)
    (fun r _ => (amplitude_product (one_lt_pow₀ ha hk.ne') (t / a ^ r)).tendsto_prod_nat)
  apply tendsto_nhds_unique hl
  refine hr.congr fun n => ?_
  rw [Function.comp_apply, split_blocks]
  refine prod_congr rfl fun r _ => prod_congr rfl fun j _ => ?_
  rw [pow_add, pow_mul, div_div, mul_comm (a ^ r)]
theorem amplitude_unit {a : ℝ} (ha : 1 < a) (t : ℝ) :
    amplitude a t ∈ Set.Icc (0 : ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (amplitude_product ha t).tendsto_prod_nat
  filter_upwards with n
  refine ⟨Finset.prod_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem fast_of_power {a : ℝ} (ha : 1 < a) {k : ℕ} (hk : 0 < k)
    (h : FastDecay (a ^ k)) : FastDecay a := by
  have hp := one_lt_pow₀ ha hk.ne'
  apply (fast_iff_product ha).mpr
  intro A hA
  obtain ⟨R, hR⟩ := (fast_iff_product hp).mp h A hA
  refine ⟨R, fun t ht => le_trans ?_ (hR t ht)⟩
  let f := fun i : ℕ => amplitude (a ^ k) (t / a ^ i)
  rw [split_amplitude ha hk, ← mul_prod_erase (range k) f (mem_range.mpr hk)]
  have hu : ∏ i ∈ (range k).erase 0, f i ≤ 1 := by
    exact prod_le_one₀ (fun _ _ => (amplitude_unit hp _).1)
      (fun _ _ => (amplitude_unit hp _).2)
  simpa [f] using mul_le_of_le_one_right (show 0 ≤ f 0 from (amplitude_unit hp _).1) hu

theorem roots_of_two {a : ℝ} (ha : 1 < a) {k : ℕ} (hk : 0 < k) (he : a ^ k = 2) :
    FastDecay a ∧ ∀ t : ℝ, ‖charFun (signLaw a) (t * π)‖ =
      ∏ r ∈ range k, |sinc (2 * (t / a ^ r * π))| := by
  refine ⟨fast_of_power ha hk (he.symm ▸ dyadic_fast), fun t => ?_⟩
  rw [char_norm ha, split_amplitude ha hk, he]
  simp_rw [dyadic_formula]

end Astra
#print axioms Astra.split_amplitude
#print axioms Astra.fast_of_power
#print axioms Astra.roots_of_two
