import Renyi.FiMean

/-! # Exponential upper bounds for the order sums at a length-typical point -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

lemma avoid (E : ℕ → Set ℝ) (hf : ∀ n, volume (E n) ≠ ⊤)
    {C c : ℝ} (hc : c < 0)
    (h : ∀ᶠ n : ℕ in atTop, volume.real (E n) ≤ exp (c*n)*C) :
    ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ E n := by
  have hs : Summable (fun n => volume.real (E n)) := by
    refine Summable.of_norm_bounded_eventually_nat ((Stationary.summable_decrease hc).mul_right C) ?_
    filter_upwards [h] with n hn
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have hsum := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  simp only [measureReal_def,ENNReal.ofReal_toReal (hf _)] at hsum
  exact ae_eventually_notMem (by rw [← hsum]; exact ENNReal.ofReal_ne_top)

lemma upper (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (hq : 0 ≤ q) (hb : freeEnergy A l q - log |l|⁻¹ < b) :
    ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, Z A l q n x < exp (b*n) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  let E (n : ℕ) := {x | exp (b*n) ≤ Z A l q n x}
  have hh : ∀ᶠ n : ℕ in atTop,
      volume.real (E n) ≤ exp ((d-b)*n)*volume.real (law A l).support := by
    filter_upwards [(freeBlock_limit A l q hq).eventually (eventually_lt_nhds
      (by linarith : freeEnergy A l q < d + log |l|⁻¹)),eventually_gt_atTop 0] with n hn hn'
    rw [freeBlock,exact_en,div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at hn
    have he : Renyi.Z A l q n * |l|^n ≤ exp (b*n)*exp ((d-b)*n) := by
      rw [← log_le_log_iff (mul_pos (Renyi.z_pos ..) (by positivity)) (by positivity),
        log_mul (Renyi.z_pos ..).ne' (by positivity),log_pow,
        log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
      rw [log_inv] at hn
      linarith only [hn]
    obtain ⟨hi,hmean⟩ := Z_mean A hl hu q n
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (Z_nn A l q n)) hi (exp (b*n))
    apply le_of_mul_le_mul_left _ (exp_pos (b*n))
    rw [← mul_assoc]
    exact (hm.trans_eq hmean).trans (mul_le_mul_of_nonneg_right he measureReal_nonneg)
  filter_upwards [avoid E (fun n => Z_bounded A hl hu q n (exp_pos _)) (sub_neg.mpr hd') hh]
    with x hx
  filter_upwards [hx] with n hn using lt_of_not_ge hn

end
end Astra.Fibres
