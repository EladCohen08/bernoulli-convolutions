import Renyi.FiSimultaneous
import Renyi.RVVariational

/-! # Order one agrees with the Lebesgue-typical ball exponent -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet)
variable {α : Type} [Fintype α] {A : Alphabet α} {l χ a b q r g t : ℝ}

lemma growth_one (H : RegularProfile (Low.rates A l) χ) (hh : χ ≤ Low.rates A l 0) :
    growth A l χ 1 = -(firstSlope (metricPressure (Low.rates A l) χ))*χ := by
  let P := metricPressure (Low.rates A l) χ
  let g := growth A l χ 1
  have hχ := H.pos
  have h0 : P 0 = 1 := by
    unfold P
    rw [metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      RandomSeries.transform_zero _ hχ,min_eq_left ((one_le_div hχ).mpr hh)]
  have hd (s : ℝ) : discretePressure (Low.rates A l) χ s * χ = freeEnergy A l s := by
    rw [discretePressure,freeEnergy,mul_assoc,div_mul_cancel₀ _ hχ.ne']
  have hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      1 ≤ (-g/χ)*t + discretePressure (Low.rates A l) χ t := by
    intro t ht ht'
    have he := optimum_bound (hh.trans_eq (zero_energy _ _).symm) (budget A l)
      zero_le_one ht ht'
    rw [one_mul] at he
    apply le_of_mul_le_mul_right _ hχ
    rw [add_mul,hd,mul_right_comm,div_mul_cancel₀ _ hχ.ne']
    unfold g growth
    linarith only [he]
  have he (t : Set.Ioi (0:ℝ)) : (P 0 - P t)/(t:ℝ) ≤ -g/χ := by
    rw [h0,div_le_iff₀ t.prop]
    linarith only [show 1 ≤ -g/χ*t+P t from H.line_one hs t.prop]
  have htop : firstSlope P ≤ -g/χ := ciSup_le he
  have hb : BddAbove (Set.range (fun t : Set.Ioi (0:ℝ) => (P 0-P t)/(t:ℝ))) :=
    ⟨_,Set.forall_mem_range.mpr he⟩
  refine le_antisymm (by
    change g ≤ -(firstSlope P)*χ
    linarith only [(le_div_iff₀ hχ).mp htop]) ?_
  have : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  refine le_ciInf fun t => (le_div_iff₀ t.prop.1).mpr ?_
  have ht : (P 0-P t)/(t:ℝ) ≤ firstSlope P := le_ciSup hb (⟨t,t.prop.1⟩ : Set.Ioi (0:ℝ))
  rw [h0,div_le_iff₀ t.prop.1] at ht
  rw [one_mul,← hd]
  have hb' : P t ≤ discretePressure (Low.rates A l) χ t := H.below t.prop.2
  change -(firstSlope P)*χ*t ≤ _
  linarith only [mul_le_mul_of_nonneg_right ht hχ.le,mul_le_mul_of_nonneg_right hb' hχ.le]

end
end Astra.Fibres
