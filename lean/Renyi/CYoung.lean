import Renyi.CWeights

/-! # A restricted Hausdorff–Young estimate, numerical inequalities -/
open Real
namespace Astra.Regularity
noncomputable section
variable {s v x y : ℝ}

lemma unit_young (hx : 0 ≤ x) (hy' : y ≤ 1)
    (hs : 1 ≤ s) (hs' : s ≤ 2) :
    x*y ≤ x^s + y^2 := by
  rcases le_total x 1 with h|h
  · have he : x^2 ≤ x^s := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' hx h (zero_le_one.trans hs) hs'
    nlinarith [sq_nonneg (x-y),sq_nonneg y,sq_nonneg x]
  have hh := Real.rpow_le_rpow_of_exponent_le h hs
  rw [Real.rpow_one] at hh
  exact (mul_le_of_le_one_right hx hy').trans (hh.trans (le_add_of_nonneg_right (sq_nonneg y)))

lemma scaled_young (hx : 0 ≤ x) (hy' : y ≤ v) (hv : 0 < v)
    (hs : 1 ≤ s) (hs' : s ≤ 2) :
    x*y ≤ v^(s⁻¹) * (x^s + y^2/v) := by
  have hp := Real.rpow_pos_of_pos hv s⁻¹
  have he := unit_young (div_nonneg hx hp.le) ((div_le_one hv).mpr hy') hs hs'
  rw [Real.div_rpow hx hp.le,Real.rpow_inv_rpow hv.le (by linarith)] at he
  field_simp at he ⊢
  linarith only [he]

end
end Astra.Regularity
