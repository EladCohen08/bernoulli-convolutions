import Renyi.CProduct
import Renyi.PlaneSplit

/-! # A continuous density from two independent subseries -/
open Real MeasureTheory Filter
namespace Astra.Regularity
open Many (Alphabet law series seqLaw)
open Planar (scatter halves measurable_scatter)
noncomputable section
variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (A : Alphabet α) {l : ℝ}

omit [MeasurableSingletonClass α] [MeasurableSpace α] in
lemma split_values (hu : l^2 < 1) (ω : ℕ → α) :
    series A l ω =
      series A (l^2) (scatter 2 ω 0) + l * series A (l^2) (scatter 2 ω 1) := by
  have hl : ‖l^2‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have ht (j : Fin 2) : HasSum (fun k : ℕ =>
      l^(2*k) * A.d (scatter 2 ω j k)) (series A (l^2) (scatter 2 ω j)) := by
    simpa only [series,pow_mul] using (RandomSeries.series_summable A.d hl (scatter 2 ω j)).hasSum
  refine HasSum.tsum_eq (HasSum.even_add_odd (f := fun i => l^i*A.d (ω i)) (ht 0) ?_)
  refine ((ht 1).mul_left l).congr_fun fun i => ?_
  symm
  change l * (l^(2*i) * A.d (ω (2*i+1))) = l^(2*i+1)*A.d (ω (2*i+1))
  rw [pow_succ]
  ring

lemma split_law (hu : l^2 < 1) :
    law A l = ((law A (l^2)).map (fun x => l*x)) ∗ law A (l^2) := by
  have hm := Many.measurable_series A (l^2)
  have hi : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  have hh : Measurable (halves (α := α)) :=
    ((measurable_pi_apply 0).comp (measurable_scatter 2)).prodMk
      ((measurable_pi_apply 1).comp (measurable_scatter 2))
  have he : (seqLaw A).map halves = (seqLaw A).prod (seqLaw A) :=
    RandomSeries.split_sequences (Many.letterLaw A)
  have hl : Measurable (fun x : ℝ => l*x) := by fun_prop
  rw [Measure.conv_comm,Measure.conv,law,law,Measure.map_map hl hm,
    Measure.map_prod_map _ _ hm (hl.comp hm),← he,Measure.map_map
    (hm.prodMap (hl.comp hm)) hh,Measure.map_map hi ((hm.prodMap (hl.comp hm)).comp hh)]
  exact congrArg (Measure.map · (seqLaw A)) (funext (split_values A hu))

theorem of_even_log_energy (hl : l ≠ 0) (hu : l^2 < 1) (ha : law A (l^2) ≪ volume)
    (he : Square.LogEnergy (law A (l^2))) :
    RapidFourier (law A l) ∧ RapidDensity (law A l) := by
  rw [split_law A hu]
  have hi := scaled_energy he hl
  exact ⟨log_product hi he,continuous_product hi he ha⟩

/-- A test in terms of the collision entropy of either half. The weights
need not be symmetric and the positions can be arbitrary real numbers. -/
theorem of_even_entropy (hl : l ≠ 0) (hu : l^2 < 1) (ha : IsAlgebraic ℚ (l^2))
    (hp : ¬ IsPisot (l^2)⁻¹) (hs : ¬ IsSalem (l^2)⁻¹)
    (hg : log (l^2)⁻¹ < Renyi.h A (l^2) 2) :
    RapidFourier (law A l) ∧ RapidDensity (law A l) := by
  have hh := Square.square_and_log A ((one_lt_inv₀ (sq_pos_of_ne_zero hl)).mpr hu) ha.inv hp hs
  rw [inv_inv] at hh
  exact of_even_log_energy A hl hu (hh hg).1.1 (hh hg).2

end
end Astra.Regularity
#print axioms Astra.Regularity.of_even_entropy
