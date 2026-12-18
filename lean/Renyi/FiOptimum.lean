import Renyi.FiExtreme

/-! # The conditional exponent and strictly feasible lines -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet)
variable {α : Type} [Fintype α] {A : Alphabet α} {l χ a b q r g t : ℝ}

def growth (A : Alphabet α) (l χ q : ℝ) := optimum (freeEnergy A l) χ q

lemma zero_energy (A : Alphabet α) (l : ℝ) : freeEnergy A l 0 = Low.rates A l 0 :=
  by simp [freeEnergy]

lemma budget (A : Alphabet α) (l : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    freeEnergy A l 0 - t*Free.logBudget A ≤ freeEnergy A l t := by
  rw [zero_energy]
  exact free_loss A l ht

lemma extreme (h : χ ≤ Low.rates A l 0) (hq : 0 ≤ q) :
    ∃ a b : ℝ, a ≤ Free.logBudget A ∧ χ ≤ b ∧ b ≤ freeEnergy A l 0 ∧
      (∀ s, 0 < s → b ≤ freeEnergy A l s + s*a) ∧ growth A l χ q = b-χ-q*a :=
  optimum_attained (free_convex A l) (h.trans_eq (zero_energy A l).symm) (budget A l) hq

lemma growth_lower (h : χ ≤ Low.rates A l 0) (hq : 0 ≤ q) (hqr : q ≤ r) :
    growth A l χ q - (r-q)*Free.logBudget A ≤ growth A l χ r := by
  obtain ⟨a,b,ha,hb,hz,hs,he⟩ := extreme h hq
  refine le_trans ?_ (line_lower (hq.trans hqr) hb hs hz)
  linarith only [he,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hqr)]

lemma growth_le (h : χ ≤ Low.rates A l 0) (hq : 0 ≤ q) :
    growth A l χ q ≤ freeEnergy A l q - χ := by
  have ht := optimum_bound (h.trans_eq (zero_energy _ _).symm) (budget A l) hq
    zero_lt_one le_rfl
  rw [one_mul,mul_one] at ht
  unfold growth
  linarith only [ht]

lemma growth_zero (h : χ ≤ Low.rates A l 0) :
    growth A l χ 0 = Low.rates A l 0 - χ := by
  refine le_antisymm (by simpa [zero_energy] using growth_le h le_rfl) ?_
  have he := line_lower le_rfl h (a := Free.logBudget A)
    (fun t ht => (sub_le_iff_le_add.mp (free_loss A l ht.le))) (zero_energy A l).ge
  simpa only [growth,zero_mul,sub_zero] using he

lemma strict_line (h : χ < Low.rates A l 0) (hq : 0 ≤ q) (hg : g < growth A l χ q) :
    ∃ a b : ℝ, χ < b ∧ (∀ s, 0 < s → b ≤ freeEnergy A l s + s*a) ∧ g < b-χ-q*a := by
  obtain ⟨a,b,_,hb,_,hs,he⟩ := extreme h.le hq
  rw [he] at hg
  rcases hb.eq_or_lt with rfl|hb
  · have hc : Continuous (fun y : ℝ => χ-χ-q*y) := by fun_prop
    obtain ⟨c,hc,hc'⟩ := (hc.continuousAt.eventually (eventually_gt_nhds hg)).exists_gt
    obtain ⟨b',hb',hb''⟩ := raise_line A h hs hc
    exact ⟨c,b',hb',hb'',by linarith only [hb',hc']⟩
  exact ⟨a,b,hb,hs,hg⟩

end
end Astra.Fibres
