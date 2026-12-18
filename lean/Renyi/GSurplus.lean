import Renyi.GUnblock
import Renyi.GJoin

/-! # Exact Rényi surplus persists at exponential resolution -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet)
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

/-- No algebraicity of the digit positions, and no separation hypothesis. -/
theorem surplus (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hq : 1 < q)
    (hh : log β < Renyi.h A β⁻¹ q) :
    Surplus A β⁻¹ q (log β) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨L,hr,hL,he⟩ := ((powers hb ha hp hs).and_eventually
    ((eventually_gt_atTop 1).and
      (eventually_slope (sub_pos.mpr hh) (Renyi.H A β⁻¹ q 1)))).exists
  obtain ⟨m,hm,rfl⟩ : ∃ m, 0 < m ∧ L = 1+m := ⟨L-1,by omega,by omega⟩
  obtain ⟨C⟩ := grouping A β⁻¹ (by decide : 0 < 1)
  obtain ⟨B⟩ := grouping A β⁻¹ hm
  obtain ⟨D⟩ := grouping A β⁻¹ (by omega : 0 < 1+m)
  let J := Regularity.combine C B D
  have h1 := J.rate (β⁻¹^(1+m)) hq
  rw [grouped_h D (by omega) hq] at h1
  have h2 := Regularity.one_piece C (β⁻¹^(1+m)) hq
  have h3 : log (β^(1+m)) ≤ Renyi.h B.A (β^(1+m))⁻¹ q := by
    rw [log_pow,← inv_pow]; linarith only [he,h1,h2]
  apply Surplus.unblock D (by omega) hq (log_pos hb)
  rw [inv_pow,← log_pow]
  exact surplus_of_join J (div_pos C.pos D.pos)
    (div_pos (mul_pos (by positivity) B.pos) D.pos)
    (one_lt_pow₀ hb (by omega)) hr hq h3

end
end Astra.Resolution
#print axioms Astra.Resolution.surplus
