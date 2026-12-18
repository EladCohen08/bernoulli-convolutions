import Renyi.MFEndBounds

/-! # The full range of slopes, including both endpoints -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open RandomSeries
variable {α : Type} [Fintype α] {l : ℝ}
variable [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ)

lemma end_positive (hp : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1) :
    EndBounds (RandomSeries.profile p d l) (log |l|⁻¹) := by
  rcases constant_or_values d with ⟨c,hd⟩|hv
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have he (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l hd,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
    have h' : RandomSeries.profile p d l = fun _ => 0 := by
      funext t
      simp only [RandomSeries.profile,he,zero_div,ciInf_const]
    rw [h']
    have hz (t) : metricPressure (fun _ => 0) (log |l|⁻¹) t = 0 := by
      rw [metricPressure,transform_const_zero (Low.gap_pos hl hu),mul_zero]
    constructor
    · exact ⟨0,fun _ _ _ => by simp only [hz,zero_mul,add_zero,le_refl]⟩
    intro t _
    rw [hz]
    simp [endSlope]
  obtain ⟨C⟩ := Many.normalize p d hp hv
  rw [profile_eq C]
  exact rate_end_bounds C.A hl hu

theorem end_bounds (hl : l ≠ 0) (hu : |l| < 1) :
    EndBounds (RandomSeries.profile p d l) (log |l|⁻¹) := by
  obtain ⟨τ,ht,hp,hf⟩ := support_law p
  rw [profile_map _ hf]
  exact end_positive _ _ hp hl hu


structure Bounds (P : ℝ → ℝ) (u : ℝ) : Prop where
  lo : 0 ≤ u
  left : ∃ K : ℝ, ∀ t : ℝ, 0 < t → P 0 ≤ K*t+P t
  bottom : ∀ t : ℝ, 0 < t → 0 ≤ u*t+P t
  top : ∀ t : ℝ, 0 < t → u*t+P t ≤ 1

theorem full_bounds (hl : l ≠ 0) (hu : |l| < 1) :
    Bounds (pressure p d l) (endSlope (RandomSeries.profile p d l) (log |l|⁻¹)) := by
  let h := RandomSeries.profile p d l
  let χ := log |l|⁻¹
  let u := endSlope h χ
  have H := regular p d hl hu
  have E := end_bounds p d hl hu
  have hlo : 0 ≤ u := le_min zero_le_one (div_nonneg (H.nn _) H.pos.le)
  have hhi : u ≤ 1 := min_le_left _ _
  have he (t : ℝ) (ht : 0 < t) :
      0 ≤ u*t+pressure p d l t ∧ u*t+pressure p d l t ≤ 1 := by
    rcases le_or_gt t 1 with ht'|ht'
    · refine ⟨add_nonneg (mul_nonneg hlo ht.le)
        (mul_nonneg (sub_nonneg.mpr ht') (H.nonnegative _)),?_⟩
      unfold pressure metricPressure
      linarith only [mul_le_mul_of_nonneg_right hhi ht.le,
        mul_le_of_le_one_right (sub_nonneg.mpr ht') (H.cap (ENNReal.ofReal t))]
    exact E.right _ ht'
  refine ⟨hlo,?_,fun t ht => (he t ht).1,fun t ht => (he t ht).2⟩
  obtain ⟨K,hK⟩ := E.left
  refine ⟨max K (1+u),?_⟩
  intro t ht
  rcases lt_or_ge t 1 with ht'|ht'
  · exact (hK t ht ht').trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le) le_rfl)
  have h0 : pressure p d l 0 ≤ 1 := by
    rw [pressure,metricPressure,sub_zero,one_mul]
    exact H.cap _
  linarith only [h0,(he t ht).1,ht',mul_le_mul_of_nonneg_right (le_max_right K (1+u)) ht.le]

end
end Astra.Multifractal
