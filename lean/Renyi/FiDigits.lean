import Renyi.FiRates

/-! # Beta-expansions in the convention with first digit at position one -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Word val law first)
open Density (dig NoOverlap)
variable {β x : ℝ} {n : ℕ}

/-- All strings of length n that start a binary beta-expansion of x.
There is no greedy or lexicographic restriction. The infinite string
is indexed from zero but has coefficients β⁻¹, β⁻², ... . -/
def betaWords (β : ℝ) (n : ℕ) (x : ℝ) :=
  univ.filter (fun w : Word Bool n => ∃ ω : ℕ → Bool, first n ω = w ∧
    (∑' i : ℕ, (β⁻¹)^(i+1) * dig (ω i)) = x)

def betaValue (β : ℝ) (n : ℕ) (w : Word Bool n) :=
  ∑ i : Fin n, (β⁻¹)^((i:ℕ)+1) * dig (w i)

/-- Distinct values of the length-n sums among the extendible words. -/
def betaSums (β : ℝ) (n : ℕ) (x : ℝ) := (betaWords β n x).image (betaValue β n)

lemma beta_value (β : ℝ) (w : Word Bool n) :
    betaValue β n w = β⁻¹ * val fair n β⁻¹ w := by
  simp only [betaValue,Many.val,Many.term,pow_succ',mul_sum,mul_assoc]
  rfl

lemma beta_words (hb : 1 < β) (n : ℕ) (x : ℝ) :
    betaWords β n x = words fair β⁻¹ n (β*x) := by
  have hp : 0 < β := by linarith
  ext w
  rw [word_iff (by positivity) ((abs_of_pos (by positivity : 0 < β⁻¹)).trans_lt
    (inv_lt_one_of_one_lt₀ hb)),betaWords,mem_filter,and_iff_right (mem_univ _)]
  apply exists_congr
  intro ω
  have he : (∑' i : ℕ, (β⁻¹)^(i+1) * dig (ω i)) = β⁻¹ * Many.series fair β⁻¹ ω := by
    simp only [Many.series,pow_succ',mul_assoc,tsum_mul_left]
    rfl
  rw [he,← div_eq_inv_mul,div_eq_iff hp.ne',mul_comm x β]

lemma beta_card (hb : 1 < β) (n : ℕ) (x : ℝ) :
    (betaSums β n x).card = (prefixes fair β⁻¹ n (β*x)).card := by
  rw [betaSums,beta_words hb,prefix_image]
  have he : betaValue β n = (fun a => β⁻¹ * a) ∘ val fair n β⁻¹ := funext (beta_value β)
  rw [he,← image_image]
  exact card_image_of_injective _ (mul_right_injective₀ (by positivity))

lemma beta_transfer (hb : 1 < β) (hu : β < 2) {P : ℝ → Prop}
    (h : ∀ᵐ y ∂volume.restrict (law fair β⁻¹).support, P y) :
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(β-1))), P (β*x) := by
  have hp : 0 < β := by linarith
  have hl : 1/2 < β⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) hp]; exact hu
  have ht := inv_lt_one_of_one_lt₀ hb
  let I := Set.Icc (0:ℝ) (1/(β-1))
  have hI : I ⊆ (fun x => β*x) ⁻¹' (law fair β⁻¹).support := by
    have he : 0 < 1/(1-β⁻¹) := one_div_pos.mpr (sub_pos.mpr ht)
    have hs := closure_minimal (interval_support fair hl ht) Measure.isClosed_support
    rw [closure_Ioo he.ne] at hs
    intro x hx
    refine hs ⟨mul_nonneg hp.le hx.1,?_⟩
    refine (mul_le_mul_of_nonneg_left hx.2 hp.le).trans_eq ?_
    have : 0 < β-1 := by linarith
    field_simp
  have hh := (ae_restrict_iff' Measure.isClosed_support.measurableSet).mp h
  let E := {y | ¬(y ∈ (law fair β⁻¹).support → P y)}
  have hz : volume ((fun x => 0+β*x) ⁻¹' E) = 0 := by
    rw [Overlap.volume_affine _ hp,show volume E = 0 from ae_iff.mp hh,mul_zero]
  have hg : ∀ᵐ x ∂volume, β*x ∈ (law fair β⁻¹).support → P (β*x) := by
    simpa [ae_iff,E,Set.preimage] using hz
  exact (ae_restrict_iff' measurableSet_Icc).mpr (hg.mono fun _ hx hy => hx (hI hy))

end
end Astra.Fibres
