import Renyi.YTests

/-! # Public endpoints for absolute continuity and square integrability -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open MeasureTheory Filter Topology
open scoped ENNReal
open Renyi (HasDensityIn)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : Measure α} [IsProbabilityMeasure p] {d : α → ℝ} {l β : ℝ}

lemma improve_full (hw : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1)
    {q : ℝ} (hq : 1 ≤ q) (hf : HasDensityIn (distribution p d l) q) :
    ∃ r : ℝ, q < r ∧ HasDensityIn (distribution p d l) r := by
  rcases constant_or_values d with ⟨_,h⟩|h
  · rw [constant_distribution p l h] at hf
    exact (against_ac (singular_point _) hf.1).elim
  obtain ⟨C⟩ := Many.normalize p d hw h
  rw [distribution_eq C l hu,Oriented.affine_iff C.pos _ (by linarith)] at hf
  obtain ⟨r,hr,he⟩ := Oriented.improve C.A hl hu hq hf
  rw [distribution_eq C l hu]
  exact ⟨r,hr,Oriented.affine_mem C.pos _ (by linarith) he⟩

variable (p d) in
/-- No algebraicity hypothesis is needed for higher integrability. -/
theorem improve (hl : l ≠ 0) (hu : |l| < 1)
    {q : ℝ} (hq : 1 ≤ q) (hf : HasDensityIn (distribution p d l) q) :
    ∃ r : ℝ, q < r ∧ HasDensityIn (distribution p d l) r := by
  obtain ⟨τ,ht,hw,he⟩ := support_law p
  rw [distribution_map he] at hf ⊢
  exact improve_full hw hl hu hq hf

variable (p d)
variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

/-- The rate at order one is the Shannon entropy rate of the distinct partial sums. -/
theorem absolute_continuity :
    distribution p d l ≪ volume ↔ log β < profile p d l 1 :=
  (density_tests hl hb ha hp hs p d).ac

theorem singularity :
    Measure.MutuallySingular (distribution p d l) volume ↔ profile p d l 1 ≤ log β :=
  (density_tests hl hb ha hp hs p d).singular

theorem square_integrability :
    HasDensityIn (distribution p d l) 2 ↔ log β < profile p d l 2 :=
  (density_tests hl hb ha hp hs p d).square

theorem moment_necessary {q : ℝ} (hq : 1 < q) (h : HasDensityIn (distribution p d l) q) :
    log β < profile p d l (ENNReal.ofReal q) :=
  (density_tests hl hb ha hp hs p d).strict q hq h

theorem beyond_two :
    (∃ r : ℝ, 2 < r ∧ HasDensityIn (distribution p d l) r) ↔ log β < profile p d l 2 := by
  rw [← square_integrability p d hl hb ha hp hs]
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  refine ⟨?_,improve p d hn (hl.trans_lt (inv_lt_one_of_one_lt₀ hb)) (by norm_num)⟩
  rintro ⟨r,hr,hf⟩
  have hac := hf.1
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution;infer_instance
  rw [Renyi.moments_iff hac (by linarith)] at hf
  rw [Renyi.moments_iff hac (by norm_num : (0:ℝ) < 2)]
  apply ((integrable_const (1:ℝ)).add hf).mono'
    ((Renyi.density_meas _).pow_const _).aestronglyMeasurable
  filter_upwards with x
  have hp' := Renyi.density_nn (distribution p d l) x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp' _)]
  simp only [Pi.add_apply]
  rcases le_total (Renyi.density (distribution p d l) x) 1 with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one hp' h (by norm_num))
      (Real.rpow_nonneg hp' _)
  exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le h (by linarith))

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.improve
#print axioms Astra.RandomSeries.absolute_continuity
#print axioms Astra.RandomSeries.singularity
#print axioms Astra.RandomSeries.square_integrability
#print axioms Astra.RandomSeries.moment_necessary
#print axioms Astra.RandomSeries.beyond_two
