import Renyi.PlanarTransfer
import Renyi.SqDistinct

/-! # Exact square-integrability on the imaginary axis

Real digits, complex multiplier iρ. The criterion is expressed using
the ordinary positive contraction ρ². The negative sign can be removed
for order two even when the digit probabilities are asymmetric.
-/
open MeasureTheory
open Complex (I)
namespace Astra.Planar
open Renyi (binary)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α) {ρ p : ℝ}

theorem imaginary_square_iff (hl : 1/2 < ρ^2) (hu : ρ^2 < 1)
    (ha : IsAlgebraic ℚ (ρ^2)) (hp : ¬ IsPisot (ρ^2)⁻¹) (hs : ¬ IsSalem (ρ^2)⁻¹) :
    HasAreaDensityIn (law A (ρ*I)) 2 ↔ Real.log (ρ^2)⁻¹ < Renyi.h A (ρ^2) 2 := by
  have h : ρ ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
  have h0 := sq_pos_of_ne_zero h
  have hb : (ρ^2)⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ h0]; linarith
  rw [imaginary_square A h hu]
  simpa only [inv_inv] using Square.square_iff_real A ((one_lt_inv₀ h0).mpr hu) hb ha.inv hp hs

theorem binary_imaginary (hl : 1/2 < ρ^2) (hu : ρ^2 < 1)
    (ha : IsAlgebraic ℚ (ρ^2)) (hd : Density.NoOverlap (ρ^2))
    (hp : 0 < p) (hp' : p < 1) :
    HasAreaDensityIn (law (binary hp hp') (ρ*I)) 2 ↔ p^2+(1-p)^2 < ρ^2 := by
  have h : ρ ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
  rw [imaginary_square _ h hu,Renyi.binary_law]
  exact Renyi.binary_square_iff hl hu ha hd hp hp'

theorem imaginary_two_thirds (hp : 0 < p) (hp' : p < 1) :
    HasAreaDensityIn (law (binary hp hp') (Real.sqrt (2/3)*I)) 2 ↔
      |p - 1/2| < Real.sqrt 3 / 6 := by
  have he : (Real.sqrt (2/3))^2 = (2:ℝ)/3 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt (2/3) ≠ 0 := by positivity
  rw [imaginary_square _ h (by rw [he]; norm_num),he,Renyi.binary_law]
  exact Renyi.square_two_thirds hp hp'

end
end Astra.Planar
#print axioms Astra.Planar.imaginary_square_iff
#print axioms Astra.Planar.binary_imaginary
#print axioms Astra.Planar.imaginary_two_thirds
