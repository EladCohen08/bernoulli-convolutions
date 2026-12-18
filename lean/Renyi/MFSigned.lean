import Renyi.MFAffine

/-! # Both signs of contraction and a dimensionless supporting-line criterion -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet law)

def admissible (h : ℝ≥0∞ → ℝ) (χ a b : ℝ) : Prop :=
  0 ≤ a ∧ b ≤ 1 ∧ ∀ q : ℝ, 0 < q → b ≤ a*q + (1-q)*(h (ENNReal.ofReal q)/χ)

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l a b : ℝ}

theorem positive_witness (hl : 0 < l) (hu : l < 1)
    (h : admissible (Low.rates A l) (log l⁻¹) a b) :
    Witness (law A l) a b := by
  have hp := log_pos ((one_lt_inv₀ hl).mpr hu)
  have he (t : ℝ) (ht : 0 < t) :
      b * log l⁻¹ ≤ freeEnergy A l t + t*(a*log l⁻¹) := by
    apply (mul_le_mul_of_nonneg_right (h.2.2 t ht) hp.le).trans_eq
    unfold freeEnergy
    rw [add_mul,mul_assoc (1-t),div_mul_cancel₀ _ hp.ne']
    ring
  obtain ⟨C⟩ := (families_of_pressure A hl hu (mul_le_of_le_one_left hp.le h.2.1) he).scheme
  have hw := C.witness hl hu (mul_nonneg h.1 hp.le)
  rwa [mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_right₀ _ hp.ne'] at hw

theorem signed_witness (hl : l ≠ 0) (hu : |l| < 1)
    (h : admissible (Low.rates A l) (log |l|⁻¹) a b) :
    Witness (law A l) a b := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have hp := sq_pos_of_ne_zero hl
  have hu' : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  rw [grouped_law C (by decide) hu hp]
  refine (positive_witness C.A hp hu' ?_).affine _ C.pos
  refine ⟨h.1,h.2.1,fun q hq => ?_⟩
  rw [Low.grouped_rates C (by decide),← sq_abs,← inv_pow,log_pow,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h.2.2 q hq

lemma dirac_witness (x : ℝ) (h : admissible (fun _ => 0) (log |l|⁻¹) a b) :
    Witness (Measure.dirac x) a b := by
  have hb : b ≤ 0 := by
    have ht : Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
        from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul a
    apply ge_of_tendsto ht
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simpa using h.2.2 t ht
  refine ⟨Measure.dirac x,inferInstance,fun _ hd hd' => False.elim ((hd.trans hd').not_ge hb),?_⟩
  rw [ae_dirac_eq]
  change ∀ c : ℝ, a < c → ∀ᶠ r in 𝓝[>] (0:ℝ), r^c ≤ (Measure.dirac x).real (closedBall x r)
  intro c hc
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hr1
  rw [measureReal_def,Measure.dirac_apply_of_mem (mem_closedBall_self (le_of_lt hr)),ENNReal.toReal_one]
  exact rpow_le_one (le_of_lt hr) hr1.le (h.1.trans hc.le)

end
end Astra.Multifractal
