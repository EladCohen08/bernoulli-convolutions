import Renyi.FullSpectrum

/-! # Cost of merging a bounded number of atoms at orders below one -/
open Real Filter Finset Topology
open scoped Classical
namespace Astra.Low
open Renyi (H h Z z_pos fiber productWeight product_pos)
open Many (Alphabet val ListBound)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {l q K : ℝ} {m : ℕ}

lemma cost_of_merging {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hq : 0 ≤ q) (hu : q < 1) :
    ∑ i ∈ s, f i ^ q ≤ (s.card:ℝ)^(1-q) * (∑ i ∈ s, f i)^q := by
  rcases hq.eq_or_lt with rfl|hp
  · simp
  have ht := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s
    (one_le_inv₀ hp |>.mpr hu.le) (f := fun i => f i ^ q) (fun _ h => rpow_nonneg (hf _ h) _)
  have he (i) (hi : i ∈ s) : (f i ^ q) ^ q⁻¹ = f i := by
    rw [← rpow_mul (hf i hi),mul_inv_cancel₀ hp.ne',rpow_one]
  rw [sum_congr rfl he] at ht
  have hn : 0 ≤ ∑ i ∈ s, f i ^ q := sum_nonneg fun i hi => rpow_nonneg (hf i hi) _
  have h1 := rpow_le_rpow (rpow_nonneg hn _) ht hq
  rw [← rpow_mul hn,inv_mul_cancel₀ hp.ne',rpow_one,
    mul_rpow (by positivity) (sum_nonneg hf),← rpow_mul (by positivity),sub_mul,
    inv_mul_cancel₀ hp.ne',one_mul] at h1
  exact h1

lemma small_product (hl : 0 < l) (hq : 0 ≤ q) (hu : q < 1)
    (hk : ListBound A l (val A m l) K) (n : ℕ) :
    Z A l q m * Z A l q n ≤ K^(1-q) * Z A l q (m+n) := by
  rw [← Renyi.z_product,Z,mul_sum]
  apply sum_le_sum
  intro z hz
  have hp : ∀ p ∈ fiber A l m n z, 0 ≤ productWeight A l m n p :=
    fun _ h => (product_pos A l (mem_filter.mp h).1).le
  rw [Renyi.weight_concat A l m n z hz]
  exact (cost_of_merging hp hq hu).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      (Renyi.fiber_card A l hl hk n z) (sub_nonneg.mpr hu.le))
      (rpow_nonneg (sum_nonneg hp) _))

lemma H_small (l : ℝ) (_hu : q < 1) (n : ℕ) : H A l q n = log (Z A l q n) / (1-q) := by
  rw [Renyi.H,show q-1 = -(1-q) by ring,neg_div_neg_eq]

lemma H_small_nonneg (l : ℝ) (hu : q < 1) (n : ℕ) : 0 ≤ H A l q n := by
  rw [H_small A l hu]
  exact div_nonneg (exact_nonneg A l hu.le _) (sub_nonneg.mpr hu.le)

lemma small_subadd (l : ℝ) (hu : q < 1) : Subadditive (H A l q) := by
  intro i j
  have h1 := log_le_log (z_pos A l q _) (small_append A l hu.le i j)
  rw [log_mul (z_pos A l q i).ne' (z_pos A l q j).ne'] at h1
  simp only [H_small A l hu]
  rw [← add_div]
  exact div_le_div_of_nonneg_right h1 (sub_nonneg.mpr hu.le)

lemma small_cost (hl : 0 < l) (hq : 0 ≤ q) (hu : q < 1) (hK : 0 < K)
    (hk : ListBound A l (val A m l) K) (n : ℕ) :
    H A l q m - log K + H A l q n ≤ H A l q (m+n) := by
  have ht := log_le_log (mul_pos (z_pos ..) (z_pos ..)) (small_product A hl hq hu hk n)
  rw [log_mul (z_pos A l q m).ne' (z_pos A l q n).ne',log_mul (by positivity)
    (z_pos A l q (m+n)).ne',log_rpow hK] at ht
  simp only [H_small A l hu]
  have hh := sub_pos.mpr hu
  field_simp
  linarith only [ht]

theorem small_bounds (hl : 0 < l) (hq : 0 ≤ q) (hu : q < 1) (hm : 0 < m)
    (hK : 0 < K) (hk : ListBound A l (val A m l) K) :
    H A l q m - log K ≤ m * h A l q ∧ m * h A l q ≤ H A l q m := by
  have he := sub_pos.mpr hu
  constructor
  · let d := H A l q m - log K
    have hh (k : ℕ) : k*d ≤ H A l q (k*m) := by
      induction k with
      | zero => simpa using H_small_nonneg A l hu 0
      | succ k ih =>
        rw [Nat.succ_mul,add_comm (k*m),Nat.cast_succ,add_mul,one_mul,add_comm _ d]
        exact (add_le_add_right ih d).trans (small_cost A hl hq hu hK hk _)
    have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
    apply ge_of_tendsto ((RandomSeries.low_limit A l hu).comp ht |>.const_mul (m:ℝ))
    filter_upwards [eventually_gt_atTop 0] with k hk'
    simp only [Function.comp_apply,Nat.cast_mul]
    have hm' : 0 < (m:ℝ) := by positivity
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (hh k) hm'.le]
  rw [RandomSeries.low_rate A l hu,H_small A l hu,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((le_div_iff₀' (by positivity : 0 < (m:ℝ))).mp (exact_le A l hu.le hm)) he.le

end
end Astra.Low
#print axioms Astra.Low.small_bounds
