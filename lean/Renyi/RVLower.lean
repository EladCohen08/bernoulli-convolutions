import Renyi.RVTypical

/-! # Sharp lower mass bound for any finite alphabet with excess counting entropy -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

lemma access_normal (A : Alphabet α)
    (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hh : log |l|⁻¹ < Low.rates A l 0)
    (he : Bounds (metricPressure (Low.rates A l) (log |l|⁻¹))
      (endSlope (Low.rates A l) (log |l|⁻¹))) :
    LengthAccess (law A l) (firstSlope (metricPressure (Low.rates A l) (log |l|⁻¹))) := by
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hχ := Low.gap_pos hn hu
  let P := metricPressure (Low.rates A l) (log |l|⁻¹)
  have h0 : P 0 = 1 := by
    simp only [P,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      RandomSeries.transform_zero _ hχ,min_eq_left ((one_le_div hχ).mpr hh.le)]
  have h1 : 1 ≤ firstSlope P := by
    have h := he.slope_le 1 zero_lt_one
    change (P 0-P 1)/1 ≤ firstSlope P at h
    rwa [h0,show P 1 = 0 by simp [P,metricPressure],sub_zero,div_one] at h
  have hβ : log |l|⁻¹ = log β := by rw [hl,inv_inv]
  rcases lt_or_ge (log |l|⁻¹) (Low.rates A l 1) with ht|ht
  · have hg : log β < Many.rate A l := by
      rw [← hβ]
      simpa [Low.rates] using ht
    have hac := (Oriented.criterion A hl hb ha hp hs).mpr hg
    exact accessible_of_ac (spread A hn hu hac) hac
      (Low.exact_of_concentrates ((Low.signed_nearby A hn hu).concentrates (Low.thick_law A hn hu)))
      ((min_le_left _ _).trans h1)
  have hw (c : ℝ) (hc : firstSlope P < c) :
      0 < volume (law A l).support ∧
        ∀ᵐ x ∂volume.restrict (law A l).support, Access (law A l) x c := by
    obtain ⟨e,hc,hc'⟩ := exists_between hc
    have hx : ∀ t : ℝ, 0 < t →
        log β ≤ freeEnergy A l t + t*(firstSlope P * log |l|⁻¹) := by
      rw [← hβ]
      exact first_line A hn hu hh ht he
    obtain ⟨m,hm,C,R,hr,hcost,hac⟩ := choose_block A hl hb ha hp hs
      (hβ ▸ hh) hx (mul_lt_mul_of_pos_right hc hχ)
    exact access_of_block hn hu hm C hr (zero_le_one.trans (h1.trans hc.le)) hc' hcost hac
  exact ⟨(hw _ (lt_add_one (firstSlope P))).1,fun c hc => (hw c hc).2⟩

end
end Astra.Scenery
