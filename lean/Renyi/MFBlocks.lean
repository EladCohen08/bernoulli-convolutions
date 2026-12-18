import Renyi.MFCompact

/-! # Finding blocks with high output entropy and low information cost -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

def freeEnergy (q : ℝ) := (1-q) * Low.rates A l (ENNReal.ofReal q)

def freeBlock (m : ℕ) (q : ℝ) :=
  log (en (wordLaw A m) (val A m l) q) / m

lemma freeBlock_anti (n : ℕ) : Antitone (freeBlock A l n) := by
  intro s t h
  exact div_le_div_of_nonneg_right
    (log_en_anti (Free.full_word A n) (val A n l) h) (by positivity)

lemma freeBlock_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => freeBlock A l n t) atTop (𝓝 (freeEnergy A l t)) := by
  by_cases he : t = 1
  · subst t
    have hz (n : ℕ) : en (wordLaw A n) (val A n l) 1 = 1 := by
      simpa only [en,rpow_one] using hist_one (wordLaw A n) (val A n l)
    simp [freeEnergy,freeBlock,hz]
  apply ((Low.discrete_limit A l (ENNReal.ofReal t)).const_mul (1-t)).congr
  intro n
  rw [Low.discrete,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (Low.cast_ne_one ht he),
    ENNReal.toReal_ofReal ht,Renyi.H,freeBlock,exact_en]
  rw [← mul_div_assoc,← mul_div_assoc,show (1-t) * -log (Renyi.Z A l t n) =
    log (Renyi.Z A l t n)*(t-1) by ring, mul_div_cancel_right₀ _ (sub_ne_zero.mpr he)]

/-- The inequalities are imposed on the limiting exact pressure. No exposed-point
or differentiability hypothesis enters this finite block selection. -/
theorem block_approximation {a b ε : ℝ}
    (hh : ∀ t : ℝ, 0 < t → b ≤ freeEnergy A l t + t*a) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ R : Law (Word α m), R.Full ∧
      R.E ((wordLaw A m).info (val A m l)) ≤ (a+ε)*m ∧ (b-ε)*m ≤ R.H (val A m l) := by
  obtain ⟨T,hT,hg⟩ := uniform_support_line (freeBlock_anti A l) (freeBlock_limit A l) hh he
  filter_upwards [hg,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  refine feasible_tilt (Free.full_word A n) _ hT ?_ ?_
  · have h := mul_le_mul_of_nonneg_right hn.1 hp.le
    rw [freeBlock,freeBlock,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',
      mul_assoc] at h
    exact h
  intro t ht
  have h := mul_le_mul_of_nonneg_right (hn.2 t ht) hp.le
  rwa [freeBlock,add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc] at h

end
end Astra.Multifractal
