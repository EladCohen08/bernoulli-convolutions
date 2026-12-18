import Renyi.FiDigits

/-! # The two binary beta-expansion counts and sharpness of the average rate -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density (dig NoOverlap)
open Many (law)
variable {β : ℝ}

lemma escort_fair : escort fair 0 = fair := by
  have he : (escort fair 0).p = fair.p := by
    funext i
    cases i <;> norm_num [fair,escort,Renyi.binary,normalizer,Density.wt]
  unfold escort fair Renyi.binary
  congr 1

/-- Entropy rates of the distinct prefix sums, at zero and one.
The fair law puts mass 2⁻ⁿ on every binary word before grouping. -/
def imageEntropy (β : ℝ) := Low.rates fair β⁻¹ 0
def fairEntropy (β : ℝ) := Many.rate fair β⁻¹

def expansionRate (β : ℝ) := log 2 - log β *
  firstSlope (metricPressure (Low.rates fair β⁻¹) (log β))

variable (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hb hu ha hp hs

/-- The rates of distinct values and words are both positive. The latter
attains its mean upper bound exactly at or above the Shannon threshold. -/
theorem beta_counts :
    0 < imageEntropy β - log β ∧
    imageEntropy β - log β ≤ expansionRate β ∧
    expansionRate β ≤ log (2 / β) ∧
    (expansionRate β = log (2 / β) ↔ log β ≤ fairEntropy β) ∧
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(β-1))),
      Tendsto (fun n : ℕ => log ((betaSums β n x).card : ℝ)/n) atTop
        (𝓝 (imageEntropy β - log β)) ∧
      Tendsto (fun n : ℕ => log ((betaWords β n x).card : ℝ)/n) atTop
        (𝓝 (expansionRate β)) := by
  have he := interval_counts fair (abs_of_pos (by positivity : 0 < β⁻¹)) hb ha hp hs hu
  rw [show wordRate fair β⁻¹ (log β) = expansionRate β by
    simp [wordRate,escort_fair,expansionRate],escort_fair,Fintype.card_bool,Nat.cast_ofNat] at he
  rw [log_div (by norm_num) (by positivity)]
  refine ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,?_⟩
  filter_upwards [beta_transfer hb hu he.2.2.2.2] with x hx
  simpa only [beta_card hb,beta_words hb,imageEntropy] using hx

omit hp hs in
theorem beta_distinct (hd : NoOverlap β⁻¹) :
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(β-1))),
      Tendsto (fun n : ℕ => log ((betaWords β n x).card : ℝ)/n) atTop (𝓝 (log (2/β))) := by
  have hp : 0 < β := by linarith
  have hl : 1/2 < β⁻¹ := by rw [one_div,inv_lt_inv₀ (by norm_num) hp]; exact hu
  obtain ⟨h1,h2⟩ := Renyi.nonexceptional hl (inv_lt_one_of_one_lt₀ hb) hd
  rw [inv_inv] at h1 h2
  have hh := beta_counts hb hu ha h1 h2
  have h0 : imageEntropy β = log 2 := by
    unfold imageEntropy fair
    rw [Low.rates,ite_eq_right ENNReal.zero_ne_top,ite_eq_right zero_ne_one,ENNReal.toReal_zero,
      Renyi.binary_h hd]
    norm_num
  have he : expansionRate β = log (2/β) := by
    apply le_antisymm hh.2.2.1
    rw [log_div (by norm_num) hp.ne',← h0]
    exact hh.2.1
  rw [← he]
  exact hh.2.2.2.2.mono fun _ h => h.2

#print axioms beta_counts
#print axioms beta_distinct

end
end Astra.Fibres
