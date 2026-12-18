import Renyi.SqUnrestricted

/-! # Exact square-integrability criterion with arbitrary real digits -/
open Real Finset Filter Polynomial MeasureTheory
namespace Astra.Square
open Many (Alphabet law)
open Renyi (HasDensityIn)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β : ℝ} {Q : ℕ}

theorem real_energy (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hq : LongPeriod β Q)
    (hg : log β < Renyi.h A β⁻¹ 2) : EnergyBound A β Q := by
  obtain ⟨_,hβ⟩ := base_exists hb ha hp hs
  obtain ⟨u,hu,hu1,ht⟩ := block_input A hb hq (difference_scales A hb ha) (sub_pos.mpr hg)
  obtain ⟨v,huv,hv⟩ := exists_between hu1
  have he := subexp_of_blocks (penalty_regular A hb hq.toPeriod hu hu1) (penalty_even A Q u)
    ht (by linarith)
  exact ⟨v,hu.trans huv,hv,amplify_subexp A hβ hq.toPeriod hu huv hv he⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem log_energy_of_bound (hb : 1 < β) (hq : Period β Q) (h : EnergyBound A β Q) :
    LogEnergy (law A β⁻¹) := by
  obtain ⟨v,hv,hv',he⟩ := h
  have hu := penalty_regular A hb hq hv hv'
  have ht : angle Q ≤ 1 := hq.small.trans (by linarith [inv_pos.mpr hu.pos_base])
  exact log_integrable hb (angle_pos hq.pos) ht hu.gentle hu.pos he (continuous_charFun.norm.pow 2)
    (char_score A hb hq hv hv')

theorem square_and_log (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hg : log β < Renyi.h A β⁻¹ 2) :
    HasDensityIn (law A β⁻¹) 2 ∧ LogEnergy (law A β⁻¹) := by
  obtain ⟨Q,hq⟩ := long_period hb
  have he := real_energy A hb ha hp hs hq hg
  exact ⟨integrable_of_energy A hb hq.toPeriod he,log_energy_of_bound A hb hq.toPeriod he⟩

/-- The values of interior digits are unrestricted. Each equality probability
is computed after merging words with identical sums. -/
theorem square_iff_real (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    HasDensityIn (law A β⁻¹) 2 ↔ log β < Renyi.h A β⁻¹ 2 :=
  ⟨Renyi.strict_real_digits A hb hu ha hp hs (by norm_num),
    fun hg => (square_and_log A hb ha hp hs hg).1⟩

theorem extra_integrability (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hf : HasDensityIn (law A β⁻¹) 2) :
    (∃ q : ℝ, 2 < q ∧ HasDensityIn (law A β⁻¹) q) ∧ LogEnergy (law A β⁻¹) := by
  have hg := (square_iff_real A hb hu ha hp hs).mp hf
  exact ⟨Renyi.improve A (by positivity) (inv_lt_one_of_one_lt₀ hb) (by norm_num) hf,
    (square_and_log A hb ha hp hs hg).2⟩

end
end Astra.Square
#print axioms Astra.Square.square_and_log
#print axioms Astra.Square.square_iff_real
#print axioms Astra.Square.extra_integrability
