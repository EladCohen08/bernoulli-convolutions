import Renyi.MFSigned

/-! # Level sets for arbitrary finite homogeneous random series on the line -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) {l a b q : ℝ}

lemma positive_alphabet_witness (hp : ∀ i, 0 < p.real {i})
    (hl : l ≠ 0) (hu : |l| < 1)
    (h : admissible (profile p d l) (log |l|⁻¹) a b) :
    Witness (distribution p d l) a b := by
  rcases constant_or_values d with ⟨c,hd⟩|hv
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have he (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l hd,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
    have h' : profile p d l = fun _ => 0 := by
      funext t
      simp only [profile,he,zero_div,ciInf_const]
    rw [constant_distribution p l hd]
    rw [h'] at h
    exact dirac_witness _ h
  obtain ⟨C⟩ := Many.normalize p d hp hv
  rw [distribution_eq C l hu]
  rw [profile_eq C] at h
  exact (signed_witness C.A hl hu h).affine _ C.pos

theorem level_witness (hl : l ≠ 0) (hu : |l| < 1)
    (h : admissible (profile p d l) (log |l|⁻¹) a b) :
    Witness (distribution p d l) a b := by
  obtain ⟨τ,ht,hp,hf⟩ := support_law p
  rw [distribution_map hf]
  rw [profile_map _ hf] at h
  exact positive_alphabet_witness _ _ hp hl hu h

lemma moment_dimension (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q) :
    Orders.HasLqDimension (distribution p d l) q
      (transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal q)) := by
  by_cases he : q = 1
  · have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
    simp [Orders.HasLqDimension,Orders.moment,he]
  exact (full p d hl hu).2.finite q hq he

/-- The upper estimate uses the observed spectrum, which includes the effect
of near coincidences in addition to exact coincidences. -/
theorem level_upper (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q) (a : ℝ) :
    dimH (level (distribution p d l) a) ≤ ENNReal.ofReal
      (a*q + (1-q)*transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal q)) := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact dim_level_le (full p d hl hu).2.thick hq (moment_dimension p d hl hu hq) a

/-- Exact Hausdorff dimension when the proposed value is feasible for all
discrete orders and touches the observed spectrum at a positive order. -/
theorem level_dimension (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 < q)
    (h : admissible (profile p d l) (log |l|⁻¹) a b)
    (he : a*q + (1-q)*transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal q) = b) :
    dimH (level (distribution p d l) a) = ENNReal.ofReal b := by
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  exact (level_witness p d hl hu h).exact (full p d hl hu).2.thick hq
    (moment_dimension p d hl hu hq.le) he

end
end Astra.RandomSeries
