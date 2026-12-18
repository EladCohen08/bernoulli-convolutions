import Renyi.RMoment

/-! # Continuous Bernoulli convolutions at both signs of two thirds -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open MeasureTheory Density Regularity
open Renyi (binary)
variable {v w p s l : ℝ}

lemma square_ac (hp : 0 < p) (hp' : p < 1)
    (hg : 2/3 < 4*p*(1-p)) (hl : |l| = 2/3) :
    bernoulliConv l p ≪ volume := by
  obtain ⟨ha,hd⟩ := power_arithmetic (l := 2/3) (by norm_num)
    (by norm_num) (n := 1) one_pos (r := 2/3) (by norm_num)
  have ht := (Renyi.binary_square_iff (by norm_num) (by norm_num) ha hd hp hp').mpr (by linarith)
  rw [← Renyi.binary_law _ hp hp'] at ht ⊢
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2/3)).mp hl with e|e
  · rw [e]
    exact ht.1
  rw [e]
  exact (signed_square (binary hp hp') (abs_of_pos (by norm_num : (0:ℝ) < 2/3))
    (by norm_num) (by norm_num) ht).1

def Strong (l p s : ℝ) : Prop :=
  RapidFourier (bernoulliConv l p) ∧ RapidDensity (bernoulliConv l p) ∧
    ∀ b : ℝ, Integrable (fun t => (1+log (2+|t|))^b * ‖charFun (bernoulliConv l p) t‖^s)

theorem strong_of_shells (hv : 0 < v) (hv' : v < 1)
    (he : SummableShells (3/2) (Dyad.Path.fee v)) (hs : 0 < s) (hs' : s ≤ 1)
    (hsl : ∀ x, Dyad.Path.fee v x ≤ s*Dyad.Path.fee w x)
    (hw : 2/3 < w) (hw' : w < 1) (hp : 0 < p) (hp' : p < 1)
    (h : w ≤ 4*p*(1-p)) (hl : |l| = 2/3) : Strong l p s := by
  have hw0 : 0 < w := by linarith
  have hm := moments hv hv' he hs hsl hw0 hw' hp hp' h hl
  have hm' := moments hv hv' he (s := 1) one_pos
    (fun x => (hsl x).trans (mul_le_mul_of_nonneg_right hs'
      ((Dyad.Path.suitable hw0 hw').nonneg x))) hw0 hw' hp hp' h hl
  have hr : RapidFourier (bernoulliConv l p) := fun k => by
    simpa only [rpow_one,rpow_natCast] using hm' k
  exact ⟨hr,hr.density (square_ac hp hp' (hw.trans_le h) hl),hm⟩

theorem interval_of_translated (hv : 0 < v) (hvw : v < w)
    (he : Dyad.Translated (3/2) (Dyad.Path.fee v)) (hw : 2/3 < w) (hw' : w < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ l p : ℝ, |l| = 2/3 → w ≤ 4*p*(1-p) → Strong l p s := by
  obtain ⟨u,hvu,huw⟩ := exists_between hvw
  have hu := hv.trans hvu
  have hu' := huw.trans hw'
  have hh := fee_shells_of hv hvu hu' he
  obtain ⟨s,hs,hs',hsl⟩ := fee_slack hu huw hw'
  refine ⟨s,hs,hs',fun l p hl hp => strong_of_shells hu hu' hh hs hs'.le hsl hw hw'
    ?_ ?_ hp hl⟩
  · nlinarith [sq_nonneg p]
  · nlinarith [sq_nonneg (1-p)]

/-- There is one exponent below one for a whole interval of biases. -/
theorem neighbourhood :
    ∃ w s : ℝ, w < 1 ∧ 0 < s ∧ s < 1 ∧
      ∀ l p : ℝ, |l| = 2/3 → w ≤ 4*p*(1-p) → Strong l p s := by
  obtain ⟨v,hv,hv1,ht⟩ := Dyad.Path.exists_translated
  obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hv1 (by norm_num : (2:ℝ)/3 < 1))
  obtain ⟨s,hs,hs',hh⟩ := interval_of_translated hv (lt_of_le_of_lt (le_max_left ..) hw) ht
    (lt_of_le_of_lt (le_max_right ..) hw) hw'
  exact ⟨w,s,hw',hs,hs',hh⟩

/-- The fair two-thirds Bernoulli convolution has a bounded continuous density.
Its Fourier transform is absolutely integrable with every logarithmic weight. -/
theorem fair_two_thirds :
    RapidFourier (bernoulliConv (2/3) (1/2)) ∧ RapidDensity (bernoulliConv (2/3) (1/2)) ∧
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ b : ℝ,
      Integrable (fun t => (1+log (2+|t|))^b * ‖charFun (bernoulliConv (2/3) (1/2)) t‖^s) := by
  obtain ⟨w,s,hw,hs,hs',ht⟩ := neighbourhood
  obtain ⟨h1,h2,h3⟩ := ht (2/3) (1/2) (by norm_num) (by linarith)
  exact ⟨h1,h2,s,hs,hs',h3⟩

end
end Astra.Translate
#print axioms Astra.Translate.neighbourhood
#print axioms Astra.Translate.fair_two_thirds
