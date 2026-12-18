import Renyi.FiGap

/-! # Strict growth from positive length and failure of weak separation -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

open scoped Pointwise

lemma common_part {E : Set ℝ} (hc : IsCompact E) (hp : 0 < volume E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → 0 < volume ((t +ᵥ E) ∩ E) := by
  have he := eventually_nhds_zero_measure_vadd_sdiff_lt hc hc.isClosed hp.ne' (μ := volume)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hd,fun t ht => ?_⟩
  have ht' : volume ((t +ᵥ E) \ E) < volume E := hδ (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  have heq := measure_inter_add_sdiff (μ := volume) (t +ᵥ E) hc.measurableSet
  rw [measure_vadd] at heq
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz,zero_add] at heq
  exact ht'.ne heq

lemma common_branch {E : Set ℝ} {a b u : ℝ} (hc : IsCompact E) (hu : u ≠ 0)
    (hp : 0 < volume ((((a-b)/u) +ᵥ E) ∩ E)) :
    0 < volume (branch E u a ∩ branch E u b) := by
  let S := (((a-b)/u) +ᵥ E) ∩ E
  have hf : volume S < ∞ := (measure_mono Set.inter_subset_right).trans_lt hc.measure_lt_top
  have hsub : branch S u b ⊆ branch E u a ∩ branch E u b := by
    rintro _ ⟨y,⟨⟨x,hx,he⟩,hy⟩,rfl⟩
    refine ⟨⟨x,hx,?_⟩,⟨y,hy,rfl⟩⟩
    change (a-b)/u + x = y at he
    change a+u*x = b+u*y
    rw [← he,mul_add,mul_div_cancel₀ _ hu]
    ring
  have h : 0 < volume.real (branch S u b) := by
    rw [branch_volume hu]
    exact mul_pos (abs_pos.mpr hu) (ENNReal.toReal_pos hp.ne' hf.ne)
  exact (ENNReal.toReal_pos_iff.mp h).1.trans_le (measure_mono hsub)

theorem surplus_of_no_gap (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hv : 0 < volume (law A l).support)
    (hg : ∀ ρ, 0 < ρ → ¬ Spacing.Gap A β ρ) : log β < Low.rates A l 0 := by
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hc := compact_support A hn hu
  obtain ⟨δ,hd,hδ⟩ := common_part hc hv
  obtain ⟨m,hm,x,y,he,h⟩ := signed_close hl hb ha hp hs hg hd
  have hh := apart_surplus hn hu hm h (common_branch hc (pow_ne_zero m hn) (hδ _ he))
  rwa [hl,log_inv,neg_neg] at hh

end
end Astra.Fibres
