import Renyi.MFSchedule

/-! # Sublinear total losses and intermediate scales -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
namespace Scheme

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ} (C : Scheme A l a b)

lemma loss_step (k : ℕ) : C.loss (k+1) = C.loss k + C.slack k * C.len k :=
  sum_range_succ _ _

lemma loss_mono : Monotone C.loss :=
  monotone_nat_of_le_succ fun n => by
    rw [C.loss_step]
    exact le_add_of_nonneg_right (mul_nonneg (C.slack_pos n).le (by positivity))

lemma slack_bound {δ : ℝ} (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ k in atTop, C.loss k + K ≤ δ * C.start k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (C.accurate.eventually (eventually_lt_nhds (half_pos hd)))
  have hh (k) (hk : N ≤ k) : C.loss k ≤ C.loss N + δ/2 * C.start k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      rw [C.step,C.loss_step,Nat.cast_add]
      linarith only [ih,mul_le_mul_of_nonneg_right (hN k hk).le
        (by positivity : 0 ≤ (C.len k:ℝ))]
  filter_upwards [eventually_ge_atTop N,
    (C.length_limit.const_mul_atTop (half_pos hd)).eventually
      (eventually_ge_atTop (C.loss N + K))] with k hk he
  linarith [hh k hk]

theorem negligible {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) (K : ℝ) :
    ∀ᶠ k in atTop, u * C.start (k+1) + C.loss (k+1) + K ≤ v * C.start k := by
  obtain ⟨w,hw,hw'⟩ := exists_between hv
  have ht := C.accurate.const_mul w
  rw [mul_zero] at ht
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (C.slack_bound (sub_pos.mpr hw) K),
    ht.eventually (eventually_lt_nhds (sub_pos.mpr hw')),C.slow] with k hk hk' hs
  have h1 := hs.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast C.grows.id_le k : (k:ℝ) ≤ C.start k) (C.slack_pos _).le)
  have h2 := mul_le_mul_of_nonneg_left h1 (hu.trans hw.le)
  have h3 := mul_le_mul_of_nonneg_right hk'.le (by positivity : 0 ≤ (C.start k:ℝ))
  rw [C.step,Nat.cast_add] at hk ⊢
  linarith only [hk,h2,h3]

end Scheme

end
end Astra.Multifractal
