import Astra.LocalEnergy
import Astra.FilterTail

/-! # Local estimates for the unused digits -/
open MeasureTheory Filter Real
namespace Astra.Analysis
open Astra.Information
noncomputable section

def price (y : ℝ) := 2 + 2*(2*|y|)^2
lemma price_pos (y) : 0 < price y := by unfold price; positivity

lemma price_int : Integrable (fun y => |phi y| * price y) := by
  refine ((phi_int.abs.const_mul 2).add (phiCost_int.const_mul 8)).mono'
    (by unfold price; have := phi_cont; fun_prop) ?_
  filter_upwards with y
  simp only [Real.norm_eq_abs,abs_mul,abs_abs, abs_of_pos (price_pos _),Pi.add_apply,phiCost]
  unfold price
  rw [mul_pow, sq_abs]
  nlinarith only [mul_nonneg (abs_nonneg y) (abs_nonneg (phi y))]

def factor := 1 + ∫ y, |phi y| * price y
lemma factor_ge : 1 ≤ factor :=
  le_add_of_nonneg_right (integral_nonneg fun y => mul_nonneg (abs_nonneg (phi y)) (price_pos y).le)

variable {S r P t : ℝ} {f : ℝ → ℝ}

theorem shifted_cap (hs : 0 < S) (hp : 0 ≤ P) (h : ∀ x, |f x| ≤ P * profile S t x)
    {b d : ℝ} (hd : |d| ≤ b*S) (x : ℝ) :
    |f (x-d)| ≤ (2+2*b^2) * (P * profile S t x) := by
  have hu : |(x-d-t)/S - (x-t)/S| ≤ b := by
    rw [← sub_div,show x-d-t-(x-t) = -d by ring,abs_div,abs_neg,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr hd
  refine (h _).trans ?_
  unfold profile
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bell_shift hu) (inv_pos.mpr hs).le) hp).trans_eq (by ring)

lemma band_cap (hs : 0 < S) (hr : 0 < r) (hrs : r ≤ S) (hp : 0 ≤ P)
    (h : ∀ x, |f x| ≤ P * profile S t x) (x : ℝ) :
    |(f - mix volume phi (2*r) f) x| ≤ factor * P * profile S t x := by
  have he : |mix volume phi (2*r) f x| ≤
      (∫ y, |phi y| * price y) * (P * profile S t x) := by
    rw [← integral_mul_const,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (price_int.mul_const _) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,mul_assoc |phi y|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply shifted_cap hs hp h (b := 2*|y|)
    rw [abs_mul,abs_of_pos (show 0 < 2*r by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hrs (abs_nonneg y)]
  exact (abs_sub _ _).trans ((add_le_add (h x) he).trans_eq (by unfold factor; ring))

def envelopeCost (B : ℝ) := (2 + 2*(2*B)^2) * factor

lemma envelopeCost_ge (B : ℝ) : 1 ≤ envelopeCost B :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) factor_ge

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem component_mass (hf : Signal f) (hs : 0 < S) (hr : 0 < r)
    (hrs : r ≤ S) (hp : 0 < P) (h : ∀ x, |f x| ≤ P * profile S t x)
    {B H V : ℝ} (hB : ∀ᵐ y ∂μ, |y| ≤ B) (hH : 0 < H) (hHS : H ≤ 2*S)
    (hv : 1 ≤ V) (he : SmallTail μ H r V) :
    mass (high μ H r f) ≤ (2 * envelopeCost B + 1) * π / V * P := by
  refine local_mass (signal_high hf H r) hs hp (envelopeCost_ge B) hv
    (t := t) ?_ ((high_energy hf he).trans
      (mul_le_mul_of_nonneg_left (energy_cap hf hs hp.le h) (by positivity)))
  intro x
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    (integrable_const (μ := μ) (envelopeCost B * P * profile S t x)) ?_) ?_
  · filter_upwards [hB] with y hy
    rw [Pi.one_apply,one_mul, Real.norm_eq_abs]
    have hd : |H*y| ≤ (2*B)*S := by
      rw [abs_mul,abs_of_pos hH]
      linarith only [mul_le_mul_of_nonneg_right hHS (abs_nonneg y),
        mul_le_mul_of_nonneg_right hy hs.le]
    exact (shifted_cap hs (mul_nonneg (zero_le_one.trans factor_ge) hp.le)
      (band_cap hs hr hrs hp.le h) hd x).trans_eq (by unfold envelopeCost; ring)
  simp

end
end Astra.Analysis
#print axioms Astra.Analysis.component_mass
