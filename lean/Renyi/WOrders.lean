import Renyi.WStrict
import Renyi.SqReal

/-! # Strict moment bounds and the exact square test with no upper bound on the base -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open MeasureTheory
open Many (law)
open Renyi (HasDensityIn)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (A : Alphabet α) {β q : ℝ} (hb : 1 < β) (ha : IsAlgebraic ℚ β)
  (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hb ha hp hs

theorem strict_order (hq : 1 < q) (hf : HasDensityIn (law A β⁻¹) q) :
    log β < Renyi.h A β⁻¹ q := by
  have hg := strict A hb ha hp hs hf.1
  simpa only [inv_inv] using Renyi.strict_algebraic A (by positivity)
    (inv_lt_one_of_one_lt₀ hb) ha.inv hq (by simpa only [inv_inv] using hg) hf

theorem some_order :
    (∃ q : ℝ, 1 < q ∧ HasDensityIn (law A β⁻¹) q) ↔ log β < Many.rate A β⁻¹ := by
  rw [← criterion A hb ha hp hs]
  exact ⟨fun ⟨_,_,h⟩ => h.1,Renyi.higher A (by positivity) (inv_lt_one_of_one_lt₀ hb)⟩

theorem square :
    HasDensityIn (law A β⁻¹) 2 ↔ log β < Renyi.h A β⁻¹ 2 :=
  ⟨strict_order A hb ha hp hs (by norm_num),fun hg => (square_and_log A hb ha hp hs hg).1⟩

theorem extra (hf : HasDensityIn (law A β⁻¹) 2) :
    (∃ q : ℝ, 2 < q ∧ HasDensityIn (law A β⁻¹) q) ∧ LogEnergy (law A β⁻¹) := by
  have hg := (square A hb ha hp hs).mp hf
  exact ⟨Renyi.improve A (by positivity) (inv_lt_one_of_one_lt₀ hb) (by norm_num) hf,
    (square_and_log A hb ha hp hs hg).2⟩

end
end Astra.Spacing
#print axioms Astra.Spacing.strict_order
#print axioms Astra.Spacing.some_order
#print axioms Astra.Spacing.square
#print axioms Astra.Spacing.extra
