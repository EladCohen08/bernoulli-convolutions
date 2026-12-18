import Renyi.YOrder
import Renyi.FullSpectrum

/-! # Density criteria in terms of the exact entropy profile -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open MeasureTheory Filter Topology
open scoped ENNReal
open Renyi (HasDensityIn)
noncomputable section

structure DensityTests (μ : Measure ℝ) (H : ℝ≥0∞ → ℝ) (χ : ℝ) : Prop where
  ac : μ ≪ volume ↔ χ < H 1
  singular : Measure.MutuallySingular μ volume ↔ H 1 ≤ χ
  square : HasDensityIn μ 2 ↔ χ < H 2
  strict : ∀ q : ℝ, 1 < q → HasDensityIn μ q → χ < H (ENNReal.ofReal q)

lemma against_ac {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Measure.MutuallySingular μ volume) :
    ¬ μ ≪ volume := by
  rintro ha
  obtain ⟨S,hm,h0,hc⟩ := h
  have h1 := ha hc
  rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
  exact one_ne_zero h1

lemma singular_point (x : ℝ) : Measure.MutuallySingular (Measure.dirac x) volume := by
  refine ⟨{x}ᶜ,(measurableSet_singleton _).compl,?_,by simp⟩
  simp

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : Measure α} [IsProbabilityMeasure p] {d : α → ℝ} {l β : ℝ}

variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

lemma test_coordinates (C : Many.Coordinates p d) :
    DensityTests (distribution p d l) (profile p d l) (log β) := by
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have h1 : profile p d l 1 = Many.rate C.A l := by
    rw [profile_eq C,Low.rates,ite_eq_right ENNReal.one_ne_top,ite_eq_left rfl]
  have hh : distribution p d l ≪ volume ↔ log β < profile p d l 1 := by
    rw [distribution_eq C l hu,Many.affine_iff C.pos,h1]
    exact Oriented.criterion C.A hl hb ha hp hs
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution;infer_instance
  refine ⟨hh,⟨fun h => le_of_not_gt (fun hg => against_ac h (hh.mpr hg)),fun h => ?_⟩,?_,?_⟩
  · rw [h1] at h
    rw [distribution_eq C l hu]
    exact Many.singular_affine C.pos _ ((Oriented.singular C.A hl hb ha hp hs).mpr h)
  · have he := Low.rates_high C.A l (by norm_num : (1:ℝ) < 2)
    norm_num at he
    rw [distribution_eq C l hu,Oriented.affine_iff C.pos _ (by norm_num : (0:ℝ)<2),
      profile_eq C,he]
    exact Oriented.square C.A hl hb ha hp hs
  intro q hq
  rw [distribution_eq C l hu,Oriented.affine_iff C.pos _ (by linarith : 0 < q),
    profile_eq C,Low.rates_high C.A l hq]
  exact Oriented.strict_order hl hb ha hp hs C.A hq

lemma positive_tests (hw : ∀ i, 0 < p.real {i}) :
    DensityTests (distribution p d l) (profile p d l) (log β) := by
  rcases constant_or_values d with ⟨c,h⟩|h
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have he (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l h,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
    have hv (q) : profile p d l q = 0 := by simp [profile,he]
    rw [constant_distribution p l h]
    have hn := log_pos hb
    refine ⟨⟨fun h => (against_ac (singular_point _) h).elim,fun h => ?_⟩,
      ⟨fun _ => by rw [hv];exact hn.le,fun _ => singular_point _⟩,
      ⟨fun h => (against_ac (singular_point _) h.1).elim,fun h => ?_⟩,
      fun _ _ h => (against_ac (singular_point _) h.1).elim⟩
    all_goals rw [hv] at h; linarith
  obtain ⟨C⟩ := Many.normalize p d hw h
  exact test_coordinates hl hb ha hp hs C

/-- Repeated digits and unused letters are allowed. No separation is assumed. -/
theorem density_tests (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) :
    DensityTests (distribution p d l) (profile p d l) (log β) := by
  obtain ⟨τ,ht,hw,hf⟩ := support_law p
  rw [distribution_map hf,profile_map _ hf]
  exact positive_tests hl hb ha hp hs hw

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.density_tests
