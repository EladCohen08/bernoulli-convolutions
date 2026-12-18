import Renyi.RFee
import Renyi.SqSign

/-! # Fourier estimates below the absolute-integrability exponent -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open MeasureTheory Density
open Dyad.Path hiding fee
variable {v w p s l : ℝ}

lemma score_power {β : ℝ} {k j : ℝ → ℝ} (h : ∀ t, j t ≤ s*k t) (n : ℕ) (x : ℝ) :
    score β k n x ^ s ≤ score β j n x := by
  rw [score,score,← Real.exp_mul,exp_le_exp,neg_mul,neg_le_neg_iff,mul_comm]
  unfold charge
  rw [mul_sum]
  exact sum_le_sum fun _ _ => h _

lemma factor_le (hw : 0 < w) (hw' : w < 1)
    (hp : 0 < p) (hp' : p < 1) (h : w ≤ 4*p*(1-p)) (x : ℝ) :
    ‖Many.factor (Renyi.binary hp hp') (x*(2*π))‖ ≤ exp (-Dyad.Path.fee w x) := by
  rw [fee_exp hw hw',smoothed,le_sqrt (norm_nonneg _) (by
    linarith [mul_nonneg hw.le (sq_nonneg (cos (π*x)))])]
  have he := two_factor hp hp' x
  simp only [Square.pure,angle,Nat.cast_one,div_one] at he
  rw [he]
  have hh : cos (π*x)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (π*x),sq_nonneg (sin (π*x))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]

lemma char_sign {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α) (hu : l^2 < 1) (t : ℝ) :
    ‖charFun (Many.law A (-l)) t‖ = ‖charFun (Many.law A l) t‖ := by
  rw [Regularity.split_law A (show (-l)^2 < 1 by rwa [neg_sq]),
    Regularity.split_law A hu,neg_sq,charFun_conv,charFun_conv,charFun_map_mul,
    charFun_map_mul,neg_mul,charFun_neg,norm_mul,norm_mul,RCLike.norm_conj]

lemma abs_sign {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α) (hu : |l| < 1) (t : ℝ) :
    ‖charFun (Many.law A l) t‖ = ‖charFun (Many.law A |l|) t‖ := by
  have hs : l^2 < 1 := by nlinarith [sq_abs l,abs_nonneg l]
  rcases le_total 0 l with hl|hl
  · rw [abs_of_nonneg hl]
  rw [abs_of_nonpos hl,char_sign A hs]

lemma char_le (hw : 0 < w) (hw' : w < 1) (hp : 0 < p) (hp' : p < 1)
    (h : w ≤ 4*p*(1-p)) (hl : |l| = 2/3) (n : ℕ) (t : ℝ) :
    ‖charFun (bernoulliConv l p) (2*π*t)‖ ≤ score (3/2) (Dyad.Path.fee w) n t := by
  rw [← Renyi.binary_law l hp hp',abs_sign _ (by rw [hl]; norm_num),hl]
  refine (Many.norm_charFun_le_prod _ (by norm_num) (by norm_num) _ (range n)).trans ?_
  rw [score,charge,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [show (3/2:ℝ)⁻¹ = 2/3 by norm_num, show (2*π*t)*(2/3:ℝ)^i = (2/3:ℝ)^i*t*(2*π) by ring]
  exact factor_le hw hw' hp hp' h _

lemma powered (hs : 0 < s) (hv : ∀ x, Dyad.Path.fee v x ≤ s*Dyad.Path.fee w x)
    (hw : 0 < w) (hw' : w < 1) (hp : 0 < p) (hp' : p < 1)
    (h : w ≤ 4*p*(1-p)) (hl : |l| = 2/3) (n : ℕ) (t : ℝ) :
    ‖‖charFun (bernoulliConv l p) (2*π*t)‖ ^ s‖ ≤ score (3/2) (Dyad.Path.fee v) n t := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact (rpow_le_rpow (norm_nonneg _) (char_le hw hw' hp hp' h hl n t) hs.le).trans
    (score_power hv n t)

end
end Astra.Translate
