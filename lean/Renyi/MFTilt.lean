import Renyi.MFDual

/-! # Finite separation of entropy and cross entropy by an exponential tilt -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Low (tilt tilt_full tilt_info tilt_at_zero)

variable {Ω I : Type} [Fintype Ω] {P : Law Ω} (hp : P.Full) (c : Ω → I)

lemma tilt_entropy (t : ℝ) :
    (tilt hp c t).H c = t * (tilt hp c t).E (P.info c) + log (en P c t) := by
  rw [Law.H,funext (tilt_info hp c t),Law.add,Law.const,Law.mul]

lemma tilt_mean_continuous :
    Continuous (fun t : ℝ => (tilt hp c t).E (P.info c)) := by
  have he := Low.continuous_en hp c
  have hz : ∀ t, en P c t ≠ 0 := fun t => (en_pos P c t).ne'
  unfold Law.E
  apply continuous_finsetSum
  intro x _
  have hx := (P.cell_pos hp c x).ne'
  have hh : Continuous (fun t => P.cell c x ^ (t-(1:ℝ))) :=
    continuous_const.rpow (continuous_id.sub continuous_const) (fun _ => Or.inl hx)
  exact ((continuous_const.mul hh).div he hz).mul continuous_const

include hp in
lemma log_en_anti : Antitone (fun q => log (en P c q)) := by
  intro u v huv
  apply log_le_log (en_pos ..)
  rw [Low.en_full hp,Low.en_full hp]
  apply P.mono
  intro x
  refine rpow_le_rpow_of_exponent_ge (P.cell_pos hp c x) ?_ (sub_le_sub_right huv _)
  rw [Law.cell_eq]
  exact P.le fun _ => flag_one _

include hp in
/-- A finite set of constraints suffices once the last one forces a small mean. -/
lemma feasible_tilt {u v T : ℝ} (hT : 0 < T)
    (hh : log (en P c 0) ≤ log (en P c T) + T*u)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) T, v ≤ log (en P c t) + t*u) :
    ∃ R : Law Ω, R.Full ∧ R.E (P.info c) ≤ u ∧ v ≤ R.H c := by
  by_cases h : (tilt hp c 0).E (P.info c) ≤ u
  · refine ⟨_,tilt_full hp c 0,h,?_⟩
    rw [tilt_at_zero]
    simpa using hl 0 ⟨le_rfl,hT.le⟩
  have hk : (tilt hp c T).H c ≤ log (en P c 0) := by
    simpa using Low.variational (tilt_full hp c T) hp c (le_refl (0:ℝ))
  have hm : (tilt hp c T).E (P.info c) ≤ u := by
    rw [tilt_entropy] at hk
    exact le_of_mul_le_mul_left (by linarith : T * (tilt hp c T).E (P.info c) ≤ T*u) hT
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT.le (tilt_mean_continuous hp c).continuousOn
    (show u ∈ Set.Icc ((tilt hp c T).E (P.info c)) ((tilt hp c 0).E (P.info c)) from
      ⟨hm,le_of_not_ge h⟩)
  refine ⟨_,tilt_full hp c t,he.le,?_⟩
  change (tilt hp c t).E (P.info c) = u at he
  rw [tilt_entropy,he,add_comm]
  exact hl t ht

end
end Astra.Multifractal
