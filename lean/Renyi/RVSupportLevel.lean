import Renyi.RVSupport

/-! # A single level set has the dimension of the full support -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Scenery
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : Measure α} [IsProbabilityMeasure p] {d : α → ℝ} {l : ℝ}

lemma cost_positive (hp : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1) :
    BoundedCost (distribution p d l) := by
  rcases constant_or_values d with ⟨c,hd⟩|hd
  · rw [constant_distribution p l hd]
    have h (x : ℝ) : BoundedCost (Measure.dirac x) := by
      refine ⟨0,fun y hy => ?_⟩
      have hxy : y ∈ ({x} : Set ℝ) := Measure.support_subset_of_isClosed
        isClosed_singleton (by simp) hy
      rw [Set.mem_singleton_iff.mp hxy]
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      rw [measureReal_def,Measure.dirac_apply' _ measurableSet_closedBall,
        Set.indicator_of_mem (mem_closedBall_self (le_of_lt hr))]
      simp
    exact h _
  obtain ⟨C⟩ := Many.normalize p d hp hd
  rw [distribution_eq C l hu]
  exact (bounded_normal C.A hl hu).affine _ C.pos

variable (p d)
theorem cost_bound (hl : l ≠ 0) (hu : |l| < 1) :
    BoundedCost (distribution p d l) := by
  obtain ⟨τ,ht,hw,hf⟩ := support_law p
  rw [distribution_map hf]
  exact cost_positive hw hl hu

theorem support_dimension (hl : l ≠ 0) (hu : |l| < 1) :
    dimH (distribution p d l).support =
      ENNReal.ofReal (min 1 (profile p d l 0 / log |l|⁻¹)) := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  have hh : pressure p d l 0 = min 1 (profile p d l 0 / log |l|⁻¹) := by
    rw [pressure,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,transform_zero _
      (Low.gap_pos hl hu)]
  have he := moment_dimension p d hl hu (le_refl 0)
  rw [ENNReal.ofReal_zero,transform_zero _ (Low.gap_pos hl hu)] at he
  refine le_antisymm ((cost_bound p d hl hu).dimension (full p d hl hu).2.thick he) ?_
  rw [← hh,← (support_level p d hl hu).2.2]
  exact dimH_mono fun _ hx => in_support hx

theorem full_size_level (hl : l ≠ 0) (hu : |l| < 1) :
    dimH (level (distribution p d l) (supportExponent p d l)) = dimH (distribution p d l).support := by
  rw [(support_level p d hl hu).2.2,support_dimension p d hl hu,pressure,
    metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,transform_zero _ (Low.gap_pos hl hu)]

theorem length_zero (hl : l ≠ 0) (hu : |l| < 1) (hh : profile p d l 0 < log |l|⁻¹) :
    volume (distribution p d l).support = 0 := by
  apply length_null
  rw [support_dimension p d hl hu,ENNReal.ofReal_lt_one]
  exact (min_le_right _ _).trans_lt ((div_lt_one (Low.gap_pos hl hu)).mpr hh)

#print axioms full_size_level

end
end Astra.RandomSeries
