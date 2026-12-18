import Renyi.MFScales

/-! # Construct the second probability law at every feasible pair of exponents -/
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

lemma frostman (hl : 0 < l) (hu : l < 1) : Frostman C.projected (b / log l⁻¹) := by
  intro d hd hd'
  have hp := log_pos ((one_lt_inv₀ hl).mpr hu)
  have ht := C.negligible (mul_pos hd hp).le ((lt_div_iff₀ hp).mp hd') (-d*log (2/(1-l)))
  apply C.between_scales hl hu
  filter_upwards [ht] with k hk r h1 h2 x
  apply (C.upper_ball hl hu k x h2).trans
  have hr := C.scale_pos hl hu (k+1)
  apply le_trans _ (rpow_le_rpow hr.le h1 hd.le)
  rw [rpow_def_of_pos hr,exp_le_exp,C.scale_log hl hu]
  linarith only [hk,C.loss_mono (Nat.le_succ k)]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma lower_mass (hl : 0 < l) (hu : l < 1) (ha : 0 ≤ a) (ω : C.Path)
    {c : ℝ} (hc : a / log l⁻¹ < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r^c ≤ (law A l).real (closedBall (C.point ω) r) := by
  have hp := log_pos ((one_lt_inv₀ hl).mpr hu)
  have ht := C.negligible ha ((div_lt_iff₀ hp).mp hc) (c*log (2/(1-l)))
  apply C.between_scales hl hu
  filter_upwards [ht] with k hk r h1 h2
  apply le_trans _ (C.lower_ball hl hu (k+1) ω h1)
  have hr := C.scale_pos hl hu k
  apply (rpow_le_rpow ((C.scale_pos hl hu (k+1)).le.trans h1) h2
    ((div_nonneg ha hp.le).trans hc.le)).trans
  rw [rpow_def_of_pos hr,exp_le_exp,C.scale_log hl hu]
  linarith only [hk]

include C in
theorem witness (hl : 0 < l) (hu : l < 1) (ha : 0 ≤ a) :
    Witness (law A l) (a/log l⁻¹) (b/log l⁻¹) := by
  refine ⟨C.projected,C.projected_probability,C.frostman hl hu,?_⟩
  filter_upwards [C.full_image hl hu] with x hx
  obtain ⟨ω,rfl⟩ := hx
  exact fun _ hc => C.lower_mass hl hu ha ω hc

end Scheme

end
end Astra.Multifractal
