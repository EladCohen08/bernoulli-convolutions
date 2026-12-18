import Renyi.Product

/-!
# Finite-size bounds for exact Rényi entropy rates
The list bound is required only at the single length used for the lower certificate.
-/

open Finset Real Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ) {q : ℝ}

lemma H_subadditive (hq : 1 < q) : Subadditive (H A l q) := by
  intro m n
  have h1 := z_pos A l q m
  have h2 := z_pos A l q n
  have hh := log_le_log (mul_pos h1 h2) (z_lower A l hq m n)
  rw [log_mul h1.ne' h2.ne'] at hh
  unfold H
  rw [← add_div,← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg hh) (by linarith)

lemma H_concat (hl : 0 < l) (hq : 1 < q) {m : ℕ} {K : ℝ} (hK : 0 < K)
    (hk : ListBound A l (val A m l) K) (n : ℕ) :
    H A l q m - log K + H A l q n ≤ H A l q (m+n) := by
  have h1 := z_pos A l q m
  have h2 := z_pos A l q n
  have hh := log_le_log (z_pos A l q (m+n)) (z_upper A l hl hq hk n)
  rw [log_mul (by positivity) (by positivity),log_rpow hK,log_mul h1.ne' h2.ne'] at hh
  have h0 := sub_pos.mpr hq
  unfold H
  field_simp
  linarith only [hh]

lemma rate_le_block (hq : 1 < q) (m : ℕ) :
    m * h A l q ≤ H A l q m := by
  cases m with
  | zero => simpa using H_nonneg A l hq 0
  | succ m =>
    rw [Nat.cast_succ,mul_comm,← le_div_iff₀ (by positivity)]
    exact ciInf_le (f := fun j : ℕ => H A l q (j+1) / ((j:ℝ)+1))
      ⟨0,by rintro _ ⟨j,rfl⟩; exact div_nonneg (H_nonneg A l hq _) (by positivity)⟩ m

theorem h_limit (hq : 1 < q) :
    Tendsto (fun n : ℕ => H A l q n / n) atTop (𝓝 (h A l q)) := by
  have he : (H_subadditive A l hq).lim = h A l q := by
    rw [Subadditive.lim,h,iInf]
    congr 1
    ext r
    constructor
    · rintro ⟨(_|n),hn,rfl⟩
      · simp at hn
      · exact ⟨n, by simp⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n+1,by simp,by simp⟩
  rw [← he]
  exact (H_subadditive A l hq).tendsto_lim
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (H_nonneg A l hq _) (by positivity)⟩

theorem rate_bounds (hl : 0 < l) (hq : 1 < q) {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 < K)
    (hk : ListBound A l (val A m l) K) :
    H A l q m - log K ≤ m * h A l q ∧ m * h A l q ≤ H A l q m := by
  refine ⟨?_,rate_le_block A l hq m⟩
  let d := H A l q m - log K
  have hh (k : ℕ) : k * d ≤ H A l q (k*m) := by
    induction k with
    | zero => simpa using H_nonneg A l hq 0
    | succ k ih =>
      rw [Nat.succ_mul,add_comm (k*m),Nat.cast_succ,add_mul,one_mul,add_comm _ d]
      exact (add_le_add_right ih d).trans (H_concat A l hl hq hK hk _)
  have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply ge_of_tendsto ((h_limit A l hq).comp ht |>.const_mul (m:ℝ))
  filter_upwards [eventually_gt_atTop 0] with k hk'
  simp only [Function.comp_apply,Nat.cast_mul]
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (hh k) hm'.le]

end
end Astra.Renyi
#print axioms Astra.Renyi.rate_bounds
