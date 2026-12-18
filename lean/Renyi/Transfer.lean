import Renyi.Energy
import Renyi.Truncation

/-!
# Transferring small branch energies to a larger order

The lower-order exponential gain is spent on a moving truncation. This
also tracks any finite logarithmic moment at the target order.
-/
open MeasureTheory Real Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l q r u δ : ℝ}

lemma branch_split (hl : 0 < l) (hu : l < 1)
    (hr : 1 < r) (hrq : r < q) (hf : HasDensityIn (law A l) q)
    (hδ : 0 < δ) (u : ℝ) (n : ℕ) :
    ∀ᵐ x ∂volume, (δ*n)^u * branchEnergy A l q n x ≤
      (δ*n)^u * exp (δ*n*(q-r)) * branchEnergy A l r n x + tail (law A l) q u δ n x := by
  filter_upwards [sum_G A hl hu hf.1 n] with x he
  have hn (a) (ha : a ∈ atoms A l n) := G_nn A hl ha x
  change ∑ a ∈ atoms A l n, G A l n a x = density (law A l) x at he
  have hw : 0 ≤ (δ*n)^u := by positivity
  unfold tail
  split_ifs with hx
  · have h1 : branchEnergy A l q n x ≤ density (law A l) x ^ q := by
      rw [← he]
      exact sum_pow_le hn (hr.trans hrq)
    have h2 : 0 ≤ branchEnergy A l r n x := sum_nonneg fun a ha => rpow_nonneg (hn a ha) _
    exact (mul_le_mul_of_nonneg_left h1 hw).trans (le_add_of_nonneg_left (by positivity))
  · rw [add_zero,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    unfold branchEnergy
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hax := hn a ha
    have hax' : G A l n a x ≤ exp (δ*n) :=
      (single_le_sum hn ha).trans (he.le.trans (le_of_not_ge hx))
    have ht := rpow_le_rpow hax hax' (sub_pos.mpr hrq).le
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] at ht
    have hp := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hax r)
    rwa [← Real.rpow_add' hax (by linarith : q-r+r ≠ 0),sub_add_cancel] at hp

lemma transfer_estimate (hl : 0 < l) (hu : l < 1)
    (hr : 1 < r) (hrq : r < q) (hf : HasDensityIn (law A l) q)
    (hδ : 0 < δ) (hw : 0 ≤ u) (hi : LogMoment (law A l) q u)
    (n : ℕ) :
    (n:ℝ) ^ u * R A l q n * (δ^u * ∫ x, density (law A l) x ^ q) ≤
    (n:ℝ) ^ u * exp (-((r-1)*(h A l r - log l⁻¹) - δ*(q-r))*n) *
      (δ^u * ∫ x, density (law A l) x ^ r) + ∫ x, tail (law A l) q u δ n x := by
  have hq := density_power (by linarith : 0 < q) hf
  have hri := lower_int hr hrq hf
  have h1 := (branchEnergy_int A hl hq n).const_mul ((δ*n)^u)
  have h2 := (branchEnergy_int A hl hri n).const_mul ((δ*n)^u * exp (δ*n*(q-r)))
  have hc := integral_mono_ae h1 (h2.add (tail_int hδ hw hi n))
    (branch_split A hl hu hr hrq hf hδ u n)
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul,integral_add h2 (tail_int hδ hw hi n),integral_const_mul,
    energy_identity A hl hq,energy_identity A hl hri] at hc
  have he : ((n:ℝ) ^ u * R A l q n * (δ^u * ∫ x, density (law A l) x ^ q)) =
      (δ*n)^u * (R A l q n * ∫ x, density (law A l) x ^ q) := by
    rw [Real.mul_rpow hδ.le (by positivity)]
    ring
  rw [he]
  refine hc.trans (add_le_add_left ?_ _)
  have hn : 0 ≤ ∫ x, density (law A l) x ^ r :=
    integral_nonneg fun x => Real.rpow_nonneg (density_nn _ _) _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (R_bound A hl hr n) hn) (by positivity))
  rw [Real.mul_rpow hδ.le (by positivity),show -((r-1)*(h A l r - log l⁻¹) - δ*(q-r))*n =
    δ*n*(q-r) + -((r-1)*(h A l r - log l⁻¹))*n by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem weighted_vanish (hl : 0 < l) (hu : l < 1)
    (hr : 1 < r) (hrq : r < q) (hg : log l⁻¹ < h A l r)
    (hf : HasDensityIn (law A l) q) (hw : 0 ≤ u) (hi : LogMoment (law A l) q u) :
    Tendsto (fun n : ℕ => (n:ℝ)^u * R A l q n) atTop (𝓝 0) := by
  let a := (r-1)*(h A l r - log l⁻¹)
  let δ := a/(2*(q-r))
  have ha : 0 < a := mul_pos (sub_pos.mpr hr) (sub_pos.mpr hg)
  have hδ : 0 < δ := div_pos ha (by linarith)
  have hb : 0 < a - δ*(q-r) := by
    have he : δ*(q-r) = a/2 := by
      unfold δ
      have := sub_pos.mpr hrq
      field_simp
    linarith
  let C := δ^u * ∫ x, density (law A l) x ^ q
  have hC : 0 < C := mul_pos (rpow_pos_of_pos hδ _) (energy_pos (by linarith) hf)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero u _ hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (δ^u * ∫ x, density (law A l) x ^ r)
  have htop := (ht.add (tail_vanish hδ hw hi)).div_const C
  rw [zero_mul,zero_add,zero_div] at htop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
  · intro n
    exact mul_nonneg (rpow_nonneg (by positivity) _) (R_pos A hl q n).le
  · intro n
    exact (le_div_iff₀ hC).mpr (transfer_estimate A hl hu hr hrq hf hδ hw hi n)

end
end Astra.Renyi
#print axioms Astra.Renyi.weighted_vanish
