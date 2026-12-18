import Renyi.OSigned

/-! # From exact Rényi entropies to the heaviest atom -/
open Real Filter Topology Finset
open scoped Classical
namespace Astra.Orders
open Many (Alphabet)
open Renyi (H Z h atoms weight weight_pos h_limit H_nonneg)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ) {q : ℝ}

def topAtom (n : ℕ) :=
  (atoms A l n).sup' ⟨_,mem_image_of_mem _ (mem_univ (fun _ => A.left))⟩ (weight A l n)

/-- The min-entropy rate, defined directly from maximum point masses. -/
def hTop :=
  ⨅ n : ℕ, -log (topAtom A l (n+1)) / ((n:ℝ)+1)

lemma topAtom_mem (n : ℕ) : ∃ x ∈ atoms A l n, weight A l n x = topAtom A l n := by
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup'
    (show (atoms A l n).Nonempty from ⟨_,mem_image_of_mem _ (mem_univ (fun _ => A.left))⟩)
    (weight A l n)
  exact ⟨x,hx,he.symm⟩

lemma topAtom_pos (n : ℕ) : 0 < topAtom A l n := by
  obtain ⟨x,hx,he⟩ := topAtom_mem A l n
  exact (weight_pos A l hx).trans_eq he

lemma topAtom_le (n : ℕ) : topAtom A l n ≤ 1 := by
  obtain ⟨x,hx,he⟩ := topAtom_mem A l n
  rw [← he]
  exact (single_le_sum (f := weight A l n) (fun _ h => (weight_pos A l h).le) hx).trans_eq
    (Renyi.weights_sum ..)

lemma topAtom_sandwich (hq : 1 < q) (n : ℕ) :
    -log (topAtom A l n) ≤ H A l q n ∧
    H A l q n ≤ (q/(q-1)) * (-log (topAtom A l n)) := by
  have ht := topAtom_pos A l n
  have hz := Renyi.z_pos A l q n
  have he := sub_pos.mpr hq
  constructor
  · have h1 : Z A l q n ≤ topAtom A l n ^ (q-1) := by
      calc
        _ ≤ ∑ z ∈ atoms A l n, weight A l n z * topAtom A l n ^ (q-1) := by
          apply sum_le_sum
          intro z h
          have hp := weight_pos A l h
          rw [power_step hp.le hq]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le (le_sup' _ h) he.le) hp.le
        _ = _ := by rw [← sum_mul,Renyi.weights_sum,one_mul]
    have hh := log_le_log hz h1
    rw [log_rpow ht] at hh
    rw [H,le_div_iff₀ he]
    linarith
  obtain ⟨x,hx,heq⟩ := topAtom_mem A l n
  have h2 : topAtom A l n ^ q ≤ Z A l q n := by
    rw [← heq]
    exact single_le_sum (f := fun x => weight A l n x ^ q)
      (fun _ h => (rpow_pos_of_pos (weight_pos A l h) q).le) hx
  have hh := log_le_log (rpow_pos_of_pos ht _) h2
  rw [log_rpow ht] at hh
  rw [H,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) he.le

lemma hTop_le_block (n : ℕ) : hTop A l ≤ -log (topAtom A l (n+1)) / ((n:ℝ)+1) := by
  apply ciInf_le _ n
  refine ⟨0,?_⟩
  rintro _ ⟨j,rfl⟩
  exact div_nonneg
    (neg_nonneg.mpr (log_nonpos (topAtom_pos A l _).le (topAtom_le A l _))) (by positivity)

theorem hTop_sandwich (hq : 1 < q) :
    hTop A l ≤ h A l q ∧ h A l q ≤ q/(q-1) * hTop A l := by
  have hv := sub_pos.mpr hq
  have ht : 0 < q/(q-1) := div_pos (by linarith) hv
  constructor
  · apply le_ciInf
    intro n
    exact (hTop_le_block A l n).trans
      (div_le_div_of_nonneg_right (topAtom_sandwich A l hq (n+1)).1 (by positivity))
  rw [← div_le_iff₀' ht]
  apply le_ciInf
  intro n
  rw [div_le_iff₀' ht,← mul_div_assoc]
  have hh := Renyi.rate_le_block A l hq (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hh
  exact (le_div_iff₀' (by positivity)).mpr (hh.trans (topAtom_sandwich A l hq (n+1)).2)

lemma ratio_infinity : Tendsto (fun q : ℝ => q/(q-1)) atTop (𝓝 1) := by
  have hv : Tendsto (fun q : ℝ => q-1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono fun _ h => by linarith
  have ht := hv.inv_tendsto_atTop.const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  change 1+(q-1)⁻¹ = q/(q-1)
  have := sub_pos.mpr hq
  field_simp
  ring

theorem h_limit_infty : Tendsto (h A l) atTop (𝓝 (hTop A l)) := by
  have he := ratio_infinity.mul_const (hTop A l)
  rw [one_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with q hq
    exact (hTop_sandwich A l hq).1
  filter_upwards [eventually_gt_atTop 1] with q hq
  exact (hTop_sandwich A l hq).2

end
end Astra.Orders
