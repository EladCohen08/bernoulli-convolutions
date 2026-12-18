import Renyi.RegularStatement
import Renyi.SqIntegral

/-! # An elementary log-weighted bound for the inversion kernel -/
open MeasureTheory Real
namespace Astra.Regularity
noncomputable section

def wave (a x : ℝ) := Complex.exp ((a*x:ℝ) * Complex.I)
def cost (k : ℕ) (a : ℝ) := (1+log (2+|a|))^k

lemma unit_wave (a x : ℝ) : ‖wave a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_bdd (a x y : ℝ) : ‖wave a x-wave a y‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [unit_wave,unit_wave]; norm_num)

lemma wave_small (a x y : ℝ) (h : |a| * |x-y| ≤ 1) :
    ‖wave a x-wave a y‖ ≤ 2*(|a| * |x-y|) := by
  have hh : ‖((a*(x-y):ℝ):ℂ)*Complex.I‖ = |a| * |x-y| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have he : wave a x-wave a y = (wave a (x-y)-1)*wave a y := by
    unfold wave
    rw [sub_mul,one_mul,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      mul_sub,sub_add_cancel]
  rw [he,norm_mul,unit_wave,mul_one,← hh]
  exact Complex.norm_exp_sub_one_le (hh.trans_le h)

lemma cost_ge (k : ℕ) (a : ℝ) : 1 ≤ cost k a := one_le_pow₀ (Square.logWeight_one a)

def kernelC (k : ℕ) : ℝ := 2*2^k*(k.factorial:ℝ)

lemma wave_diff (k : ℕ) (a x y R : ℝ) (hr : 0 ≤ R) (he : |x-y| ≤ exp (-R)) :
    (1+R)^k * ‖wave a x-wave a y‖ ≤ kernelC k * cost k a := by
  let L := 1+log (2+|a|)
  have hl : 1 ≤ L := Square.logWeight_one _
  have hp : 0 ≤ L := zero_le_one.trans hl
  have hf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rcases le_or_gt (1+R) (2*L) with h|h
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h k)
      (wave_bdd a x y) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_pow]
    change 2^k * L^k * 2 ≤ 2*2^k*(k.factorial:ℝ)*L^k
    nlinarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ 2^k*L^k by positivity)]
  let u := (1+R)/2
  have hu : 0 ≤ u := by unfold u; positivity
  have hd : |a| * |x-y| ≤ exp (-u) := by
    calc
      _ ≤ exp (log (2+|a|)) * exp (-R) :=
        mul_le_mul (by rw [exp_log (by positivity)]; linarith) he (abs_nonneg _) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold u; unfold L at h; linarith
  have h1 := wave_small a x y (hd.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hu)))
  have h2 := (div_le_iff₀ (show 0 < (k.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp u hu k)
  have h3 : u^k * exp (-u) ≤ k.factorial := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (k.factorial:ℝ)]
    exact h2
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hd two_pos.le))
    (by positivity : 0 ≤ (1+R)^k)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (a := kernelC k) (by unfold kernelC; positivity)
    (cost_ge k a))
  rw [show 1+R = 2*u by unfold u; ring,mul_pow]
  unfold kernelC
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(2:ℝ)^k by positivity)]

end
end Astra.Regularity
