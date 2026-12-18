import Renyi.RPower

/-! # Integrable fractional powers with all logarithmic weights -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open MeasureTheory Density
open Dyad.Path hiding fee
open Regularity (log_scale)
variable {v w p s l : ℝ}

lemma rescaled {c : ℝ} {f : ℝ → ℝ} (hc : c ≠ 0)
    (ht : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hi : ∀ b : ℝ, Integrable (fun t => logWeight b t * f (c*t))) (b : ℝ) :
    Integrable (fun t => logWeight b t * f t) := by
  obtain ⟨d,hd⟩ := exists_nat_gt b
  have he := ((hi d).comp_mul_left' (inv_ne_zero hc)).const_mul ((1+log (1+|c⁻¹|⁻¹))^d)
  refine he.mono' ((continuous_logWeight b).mul ht).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h1 := logWeight_one t
  have hp := zero_lt_one.trans_le h1
  have ht' := hn t
  change ‖logWeight b t * f t‖ ≤ (1+log (1+|c⁻¹|⁻¹))^d *
    (logWeight d (c⁻¹*t) * f (c*(c⁻¹*t)))
  rw [mul_inv_cancel_left₀ hc,logWeight,logWeight,Real.norm_of_nonneg (by positivity),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht'
  refine (Real.rpow_le_rpow_of_exponent_le h1 hd.le).trans ?_
  rw [Real.rpow_natCast,Real.rpow_natCast,← mul_pow]
  exact pow_le_pow_left₀ hp.le (log_scale (inv_ne_zero hc) _) _

lemma moments (hv : 0 < v) (hv' : v < 1) (he : SummableShells (3/2) (Dyad.Path.fee v))
    (hs : 0 < s) (hs' : ∀ x, Dyad.Path.fee v x ≤ s*Dyad.Path.fee w x)
    (hw : 0 < w) (hw' : w < 1) (hp : 0 < p) (hp' : p < 1)
    (h : w ≤ 4*p*(1-p)) (hl : |l| = 2/3) (b : ℝ) :
    Integrable (fun t => (1+log (2+|t|))^b * ‖charFun (bernoulliConv l p) t‖^s) := by
  obtain ⟨L,hL,hg⟩ := good_gentle (suitable hv hv')
  have hc : Continuous (fun t => ‖charFun (bernoulliConv l p) t‖^s) :=
    continuous_charFun.norm.rpow_const fun _ => Or.inr hs.le
  refine rescaled (by positivity : 2*π ≠ 0) hc (fun t => by positivity) ?_ b
  refine log_integrable (by norm_num : (1:ℝ) < 3/2) (a := 1) one_pos le_rfl hg hL he
    (hc.comp (show Continuous (fun t => 2*π*t) by fun_prop)) ?_
  intro n t
  rw [div_one]
  exact powered hs hs' hw hw' hp hp' h hl n t

end
end Astra.Translate
