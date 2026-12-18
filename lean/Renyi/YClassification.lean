import Renyi.YBlock
import Renyi.YDecay

/-! # The entropy criterion for a signed real contraction -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}
variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

open Many (law rate)
variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

lemma pair_fine (hh : log β < rate A l) : ∃ H : ℝ, log (1/l^2) < H ∧ Many.Fine C.A (l^2) H := by
  have h2 : 1 < β^2 := one_lt_pow₀ hb (by decide)
  have hr : log (β^2) < rate C.A ((β^2)⁻¹) := by
    rw [log_pow,← pair_l hl,Low.grouped_rate C (by decide),Nat.cast_ofNat]
    linarith
  have hl' : 0 < (β^2)⁻¹ := by positivity
  obtain ⟨K,s,hK,hk⟩ := Renyi.real_lists C.A hl' (inv_lt_one_of_one_lt₀ h2) (ha.pow _).inv
  obtain ⟨r,hr',_,hrg⟩ := Renyi.order_from_Shannon C.A (β^2)⁻¹ hl'
    (Renyi.poly_cheap C.A hK hk) (by norm_num : (1:ℝ) < 2) hr
  have ha' : log β < Renyi.h A l r := by
    rw [log_pow,← pair_l hl,grouped_h C (by decide) hr',Nat.cast_ofNat] at hrg
    linarith
  have hu := surplus_pair C hr' (signed_surplus A hl hb ha hp hs hr' ha')
  rw [one_div,show (l^2)⁻¹ = β^2 by rw [pair_l hl,inv_inv],log_pow,Nat.cast_ofNat]
  exact hu.fine hr'

variable (A) in
theorem criterion : law A l ≪ volume ↔ log β < rate A l := by
  refine ⟨Oriented.strict A hl hb ha hp hs,fun hh => ?_⟩
  obtain ⟨B⟩ := grouping A l (by decide : 0 < 2)
  have h0 : 0 < l^2 := by rw [pair_l hl];positivity
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  rw [grouped_law B (by decide) hu h0,Many.affine_iff B.pos]
  obtain ⟨H,hH,hf⟩ := pair_fine B hl hb ha hp hs hh
  exact Resolution.density_of_fine B.A h0
    (by rw [← sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
    hf hH (pair_decay B hl hb ha hp hs)

variable (A) in
theorem singular : Measure.MutuallySingular (law A l) volume ↔ rate A l ≤ log β := by
  rw [← not_lt,← Oriented.criterion A hl hb ha hp hs]
  constructor
  · rintro ⟨S,hm,h0,hc⟩ hac
    have h1 := hac hc
    rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
    exact one_ne_zero h1
  obtain ⟨B⟩ := grouping A l (by decide : 0 < 2)
  have h0 : 0 < l^2 := by rw [pair_l hl];positivity
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  rw [grouped_law B (by decide) hu h0,Many.affine_iff B.pos]
  intro h
  exact Many.singular_affine B.pos _ (Many.singular_of_not_ac B.A h0
    (by rw [← sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide)) h)

end
end Astra.Oriented
#print axioms Astra.Oriented.criterion
#print axioms Astra.Oriented.singular
