import Renyi.FiOne

/-! # Length, true prefix mass and local dimension in the same normalization -/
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

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Low.rates A l 0)

def coordinates : Many.Coordinates (letterLaw A) A.d :=
  ⟨A,0,1,zero_lt_one,fun i => by
    rw [measureReal_def,Many.single,ENNReal.toReal_ofReal (A.pos _).le],by simp⟩

omit [MeasurableSingletonClass α] in
lemma law_eq : RandomSeries.distribution (letterLaw A) A.d l = law A l := rfl

lemma profile_eq (l : ℝ) :
    RandomSeries.profile (letterLaw A) A.d l = Low.rates A l :=
  RandomSeries.profile_eq (coordinates A) l

include hl hb ha hp hs hh

lemma lengths :
    0 < volume (law A l).support ∧
    ∀ᵐ x ∂volume.restrict (law A l).support,
      x ∈ level (law A l) (firstSlope (metricPressure (Low.rates A l) (log β))) := by
  have h := RandomSeries.length_dimension (letterLaw A) A.d hl hb ha hp hs
    (by rwa [profile_eq])
  rwa [RandomSeries.supportExponent,RandomSeries.pressure,profile_eq,hl,inv_inv,law_eq] at h

theorem weight_at_typical :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∃ d,
      x ∈ level (law A l) d ∧ Tendsto (exponent A l 1 x) atTop (𝓝 (-(d*log β))) := by
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have H := regular_rates A hn hu
  rw [hl,inv_inv] at H
  have h := fixed_order A hl hb ha hp hs hh zero_le_one
  rw [growth_one H hh.le,neg_mul] at h
  filter_upwards [(lengths A hl hb ha hp hs hh).2,h] with x hx h' using ⟨_,hx,h'⟩

end
end Astra.Fibres
