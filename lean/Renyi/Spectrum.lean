import Renyi.Arithmetic
import Renyi.Pressure
import Renyi.Openness

/-!
# Entropy and the integrability spectrum

At any prescribed finite order above one, a density moment forces a
strict Rényi gap if the Shannon gap is strict and list costs are sublinear.
For algebraic contractions the latter holds for all real digit positions.
-/
open MeasureTheory Real Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l q a : ℝ}

theorem strict_of_cheap (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hk : CheapLists A l) (hg : log l⁻¹ < rate A l)
    (hf : HasDensityIn (law A l) q) : log l⁻¹ < h A l q := by
  obtain ⟨r,hr,hrq,hrg⟩ := order_from_Shannon A l hl hk hq hg
  obtain ⟨s,hs,hsf⟩ := improve A hl hu hq.le hf
  exact interpolate A l hr hrq hs hrg (necessary A hl hu (hq.trans hs) hsf)

theorem strict_algebraic (hl : 0 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hq : 1 < q) (hg : log l⁻¹ < rate A l)
    (hf : HasDensityIn (law A l) q) : log l⁻¹ < h A l q := by
  obtain ⟨C,s,hC,hk⟩ := real_lists A hl hu ha
  exact strict_of_cheap A hl hu hq (poly_cheap A hC hk) hg hf

/-- Arbitrary real digits. Neither a restriction on unit-circle
conjugates nor a logarithmic moment hypothesis appears here. -/
theorem strict_real_digits (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hp : ¬ IsPisot a) (hs : ¬ IsSalem a)
    (hq : 1 < q) (hf : HasDensityIn (law A a⁻¹) q) :
    log a < h A a⁻¹ q := by
  have hg := Many.strict A ha ha' halg hp hs hf.1
  simpa only [inv_inv] using strict_algebraic A (by positivity)
    (inv_lt_one_of_one_lt₀ ha) halg.inv hq (by simpa only [inv_inv] using hg) hf

/-- The entropy threshold gives a necessary lower bound on the tail
at *every* level. -/
theorem tail_at_failure (hl : 0 < l) (hu : l < 1) (hk : CheapLists A l)
    (hg : log l⁻¹ < rate A l) (hac : law A l ≪ volume) :
    ∃ C D : ℝ, 1 < C ∧ 1 ≤ D ∧
    ∀ q : ℝ, 1 < q → h A l q ≤ log l⁻¹ →
      ∀ v : ℝ, 1 ≤ v → (D * C^(q-1))⁻¹ ≤ v^(q-1) * F (law A l) v := by
  obtain ⟨C,D,H⟩ := tail_law A hl hu hac
  exact ⟨C,D,H.one_lt,H.one_le,fun _ hq hh _ hv =>
    H.lower hac hq.le (fun hf => hh.not_gt (strict_of_cheap A hl hu hq hk hg hf)) hv⟩

theorem some_order (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hp : ¬ IsPisot a) (hs : ¬ IsSalem a) (hd : ∀ i, IsAlgebraic ℚ (A.d i)) :
    (∃ q : ℝ, 1 < q ∧ HasDensityIn (law A a⁻¹) q) ↔
    ∃ q : ℝ, 1 < q ∧ log a < h A a⁻¹ q := by
  constructor
  · rintro ⟨q,hq,hf⟩
    exact ⟨q,hq,strict_real_digits A ha ha' halg hp hs hq hf⟩
  · rintro ⟨q,hq,hh⟩
    have hac := (criterion A ha ha' halg hp hs hd).mpr (hh.trans_le (h_le_Shannon A _ hq))
    exact higher A (by positivity) (inv_lt_one_of_one_lt₀ ha) hac

end
end Astra.Renyi
#print axioms Astra.Renyi.strict_real_digits
#print axioms Astra.Renyi.some_order
#print axioms Astra.Renyi.tail_at_failure
