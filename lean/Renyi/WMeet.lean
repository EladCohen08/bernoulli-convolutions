import Many.Endpoint
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Renyi.WNever

/-! # Small translations preserve a positive common part -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {β δ s t v : ℝ} {m n : ℕ} {A : Alphabet α}

open MeasureTheory Topology
open scoped Pointwise
variable {f : ℝ → ℝ}

lemma common_set (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable f) (hm : 0 < ∫ x, f x) :
    ∃ K : Set ℝ, (∀ x ∈ K, 0 < f x) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| < δ → 0 < volume ((t +ᵥ K) ∩ K) := by
  have hs := (integral_pos_iff_support_of_nonneg hn hi).mp hm
  have hm' : MeasurableSet (Function.support f) := hf (measurableSet_singleton 0).compl
  obtain ⟨K,hK,hc,hp⟩ := hm'.exists_lt_isCompact hs
  have he := eventually_nhds_zero_measure_vadd_sdiff_lt hc hc.isClosed hp.ne' (μ := volume)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨K,fun x hx => lt_of_le_of_ne (hn x) (Ne.symm (hK hx)),δ,hd,fun t ht => ?_⟩
  have ht' : volume ((t +ᵥ K) \ K) < volume K := hδ (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  have heq := measure_inter_add_sdiff (μ := volume) (t +ᵥ K) hc.measurableSet
  rw [measure_vadd] at heq
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz,zero_add] at heq
  exact ht'.ne heq

lemma common_mass (A : Alphabet α) (hb : 1 < β) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hi : Integrable f) (hm : 0 < ∫ x, f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m (u v : Word α m), |β^m*(val A m β⁻¹ u-val A m β⁻¹ v)| < δ →
      0 < ∫ x, min (Many.branch A β⁻¹ f u x) (Many.branch A β⁻¹ f v x) := by
  obtain ⟨K,hK,δ,hd,hδ⟩ := common_set hf hn hi hm
  have hp : 0 < β := by linarith
  have hl : 0 < β⁻¹ := by positivity
  refine ⟨δ,hd,fun m u v huv => ?_⟩
  have hn' := Many.branch_nonneg (m := m) A hl hn
  have hi' := Many.branch_int (m := m) A hl hi
  apply (integral_pos_iff_support_of_nonneg (fun x => le_min (hn' u x) (hn' v x))
    ((hi' u).inf (hi' v))).mpr
  let t := β^m*(val A m β⁻¹ u-val A m β⁻¹ v)
  let E := (t +ᵥ K) ∩ K
  let T (x : ℝ) := -β^m * val A m β⁻¹ v + β^m*x
  have he : 0 < volume (T ⁻¹' E) := by
    unfold T
    rw [Overlap.volume_affine _ (pow_pos hp m)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (hδ t huv).ne'
  refine he.trans_le (measure_mono ?_)
  intro x hx
  obtain ⟨⟨y,hy,hy'⟩,hx'⟩ : T x ∈ (t +ᵥ K) ∩ K := hx
  change t + y = T x at hy'
  have hu : (x-val A m β⁻¹ u)/(β⁻¹)^m = y := by
    rw [inv_pow,div_inv_eq_mul]
    unfold t T at hy'
    linarith only [hy']
  have hv : (x-val A m β⁻¹ v)/(β⁻¹)^m = T x := by unfold T; rw [inv_pow,div_inv_eq_mul]; ring
  apply ne_of_gt
  change 0 < min (Many.branch A β⁻¹ f u x) (Many.branch A β⁻¹ f v x)
  unfold Many.branch
  rw [hu,hv]
  exact lt_min (div_pos (mul_pos (Many.positive ..) (hK y hy)) (by positivity))
    (div_pos (mul_pos (Many.positive ..) (hK _ hx')) (by positivity))

end
end Astra.Spacing
