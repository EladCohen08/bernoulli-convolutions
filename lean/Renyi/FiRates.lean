import Renyi.FiNames

/-! # The mean number of names and the typical number need not have the same exponent -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (hh : log β < Low.rates A l 0)

include hl hb hh in
theorem rate_test :
    wordRate A l (log β) ≤ log (Fintype.card α) - log β ∧
    (wordRate A l (log β) = log (Fintype.card α) - log β ↔
       log β ≤ Many.rate (escort A 0) l) := by
  let B := escort A 0
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hχ := log_pos hb
  have hc : log |l|⁻¹ ≤ RandomSeries.profile (letterLaw B) B.d l 0 := by
    rw [profile_eq,hl,inv_inv,show B = escort A 0 from rfl,escort_zero]
    exact hh.le
  have he := RandomSeries.supportExponent_ge _ _ hn hu hc
  have hf := RandomSeries.supportExponent_gt_iff _ _ hn hu hc
  rw [RandomSeries.supportExponent,RandomSeries.pressure,profile_eq,hl,inv_inv] at he hf
  have heq : Low.rates B l 1 = Many.rate B l := by simp [Low.rates]
  rw [heq] at hf
  have hg := mul_le_mul_of_nonneg_left he hχ.le
  rw [mul_one] at hg
  unfold wordRate
  refine ⟨sub_le_sub_left hg _,?_⟩
  rw [sub_right_inj]
  constructor
  · intro h
    exact le_of_not_gt fun h' => (mul_lt_mul_of_pos_left (hf.mpr h') hχ).ne
      ((mul_one _).trans h.symm)
  intro h
  have he' := le_of_not_gt (fun ht => h.not_gt (hf.mp ht))
  exact le_antisymm
    ((mul_le_mul_of_nonneg_left he' hχ.le).trans_eq (mul_one _)) hg

variable (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

/-- Here h₀, the entropy of order zero, is already strictly supercritical.
The assertion needs no separation, algebraicity or uniformity of the digits. -/
theorem interval_counts (hb' : β < 2) :
    0 < Low.rates A l 0 - log β ∧
    Low.rates A l 0 - log β ≤ wordRate A l (log β) ∧
    wordRate A l (log β) ≤ log (Fintype.card α) - log β ∧
    (wordRate A l (log β) = log (Fintype.card α) - log β ↔
       log β ≤ Many.rate (escort A 0) l) ∧
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (fun n : ℕ => log ((prefixes A l n x).card : ℝ)/n) atTop
        (𝓝 (Low.rates A l 0 - log β)) ∧
      Tendsto (fun n : ℕ => log ((words A l n x).card : ℝ)/n) atTop
        (𝓝 (wordRate A l (log β))) := by
  have hh' := signed_surplus A hl hb hb' ha hp hs
  exact ⟨sub_pos.mpr hh',rate_lower A hl hb ha hp hs hh',(rate_test A hl hb hh').1,
    (rate_test A hl hb hh').2,(count_limit A hl hb ha hp hs hh').and
      (word_count A hl hb ha hp hs hh')⟩

#print axioms pressures
#print axioms interval_counts

end
end Astra.Fibres
