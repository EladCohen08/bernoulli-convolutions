import Renyi.FiBorder

/-! # Counting words and distinct sums on the very same fibre -/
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

/-- Using membership in the support for the tail is equivalent to requiring
an actual infinite continuation. -/
lemma word_iff (hn : l ≠ 0) (hu : |l| < 1) {w : Word α n} :
    w ∈ words A l n x ↔ ∃ ω : ℕ → α, first n ω = w ∧ Many.series A l ω = x := by
  rw [words,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [coding A hn hu] at hy
    obtain ⟨ω,rfl⟩ := hy
    let ξ := fun i : ℕ => if h : i < n then w ⟨i,h⟩ else ω (i-n)
    have he : first n ξ = w := by funext i; simp [ξ,first]
    refine ⟨ξ,he,?_⟩
    rw [split_series A hu n ξ,he]
    simp [ξ]
  rintro ⟨ω,rfl,rfl⟩
  exact reaches A hn hu n ω

omit [MeasurableSingletonClass α] in
lemma prefix_image (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) :
    prefixes A l n x = (words A l n x).image (val A n l) := by
  ext t
  rw [mem_prefixes,mem_image]
  constructor
  · rintro ⟨ht,he⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp ht
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨mem_image_of_mem _ (mem_univ w),(mem_filter.mp hw).2⟩

def wordRate (A : Alphabet α) (l χ : ℝ) := log (Fintype.card α) -
  χ * firstSlope (metricPressure (Low.rates (escort A 0) l) χ)

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Low.rates A l 0)
include hl hb ha hp hs hh

lemma rate_lower : Low.rates A l 0 - log β ≤ wordRate A l (log β) := by
  have hK := (lengths A hl hb ha hp hs hh).1
  have : NeZero (volume.restrict (law A l).support) :=
    ⟨fun hz => hK.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) hz)⟩
  obtain ⟨x,hx,hx₁,hx₂⟩ := ((ae_restrict_mem Measure.isClosed_support.measurableSet).and
    ((count_limit A hl hb ha hp hs hh).and (word_count A hl hb ha hp hs hh))).exists
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  refine le_of_tendsto_of_tendsto hx₁ hx₂ (Eventually.of_forall fun n => ?_)
  have he := Z_pos hn hu hx 0 n
  rw [Z_zero] at he
  refine div_le_div_of_nonneg_right (log_le_log he (Nat.cast_le.mpr ?_)) (by positivity)
  rw [prefix_image]
  exact card_image_le

/-- Both pressures hold on the same set of full length. Only the word
pressure, which tilts before merging, is asserted for negative orders. -/
theorem pressures :
    0 < volume (law A l).support ∧
    ∀ᵐ x ∂volume.restrict (law A l).support,
      (∀ q : ℝ, 0 ≤ q → Tendsto (exponent A l q x) atTop (𝓝 (growth A l (log β) q))) ∧
      (∀ q : ℝ, Tendsto (wordExponent A l q x) atTop (𝓝 (wordGrowth A l (log β) q))) :=
  ⟨(lengths A hl hb ha hp hs hh).1,(simultaneous A hl hb ha hp hs hh).and
    (word_pressure A hl hb ha hp hs hh)⟩

end
end Astra.Fibres
