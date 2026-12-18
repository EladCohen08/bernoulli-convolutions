import Renyi.XConcrete
import Renyi.RTwoThirds

/-! # An explicit bias interval and Fourier powers below one -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open MeasureTheory Regularity Density
open Dyad.Cert (explicit_translated u_pos u_lt)
variable {s w p l : ℝ}

lemma weighted_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : s*y+(1-s) ≤ x) : -log x ≤ s*(-log y) := by
  have h1 := log_le_sub_one_of_pos (div_pos hy hx)
  have h2 := log_le_sub_one_of_pos (div_pos one_pos hx)
  rw [log_div hy.ne' hx.ne'] at h1
  rw [log_div one_ne_zero hx.ne',log_one] at h2
  have h3 := (div_le_one hx).mpr h
  rw [add_div,mul_div_assoc,show (1-s)/x=(1-s)*(1/x) by ring] at h3
  linarith only [mul_le_mul_of_nonneg_left h1 hs,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs'),h3]

lemma contract_fee (hs : 0 < s) (hs' : s ≤ 1) (hw : 0 < w) (hw' : w < 1) (z : ℝ) :
    Dyad.Path.fee (s*w) z ≤ s*Dyad.Path.fee w z := by
  have hu : s*w < 1 := (mul_le_of_le_one_left hw.le hs').trans_lt hw'
  have h := weighted_log (mixed_pos Dyad.Path.fair 1 (mul_pos hs hw) hu z)
    (mixed_pos Dyad.Path.fair 1 hw hw' z) hs.le hs' (by unfold mixed; linarith)
  unfold Dyad.Path.fee penalty
  linarith only [h]

/-- A single concrete inequality suffices for both signs and variable bias. -/
theorem two_thirds_power (hl : |l| = 2/3) (hs : 0 < s) (hs' : s ≤ 1)
    (hp : 96158/100000 < s*(4*p*(1-p))) : Strong l p s := by
  have h0 : Dyad.Cert.u < s*(4*p*(1-p)) := hp
  have hp0 : 0 < 4*p*(1-p) := pos_of_mul_pos_right (u_pos.trans h0) hs.le
  have hp1 : 4*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
  have hp' : 0 < p := by nlinarith [sq_nonneg p]
  have hp'' : p < 1 := by nlinarith [sq_nonneg (1-p)]
  obtain ⟨w,hw,hw'⟩ := exists_between ((div_lt_iff₀' hs).mpr h0)
  have hu := (div_lt_iff₀' hs).mp hw
  have hw0 : 2/3 < w := by
    have h1 : 2/3 < Dyad.Cert.u := by norm_num [Dyad.Cert.u]
    exact h1.trans (lt_of_le_of_lt (le_div_self u_pos.le hs hs') hw)
  have hw1 := hw'.trans_le hp1
  have hw2 : 0 < w := by linarith
  have hv := (mul_le_of_le_one_left hw2.le hs').trans_lt hw1
  exact strong_of_shells (mul_pos hs hw2) hv (fee_shells_of u_pos hu hv explicit_translated)
    hs hs' (contract_fee hs hs' hw2 hw1) hw0 hw1 hp' hp'' hw'.le hl

theorem bias_interval (hl : |l| = 2/3) (hp : |p-1/2| ≤ 49/500) :
    RapidFourier (bernoulliConv l p) ∧ RapidDensity (bernoulliConv l p) ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ b : ℝ,
        Integrable (fun t => (1+log (2+|t|))^b * ‖charFun (bernoulliConv l p) t‖^s) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at h
  obtain ⟨h1,h2,h3⟩ := two_thirds_power (p := p) hl (s := 999999/1000000)
    (by norm_num) (by norm_num) (by linarith)
  exact ⟨h1,h2,_,by norm_num,by norm_num,h3⟩

end
end Astra.Translate
#print axioms Astra.Translate.two_thirds_power
#print axioms Astra.Translate.bias_interval
