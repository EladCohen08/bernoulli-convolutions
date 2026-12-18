import Renyi.GRegrid

/-! # True finite observations at any sufficiently fine resolution -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet val)
variable {α : Type} [Fintype α] {A : Alphabet α} {q β ε : ℝ}

def moment (A : Alphabet α) (l q : ℝ) (n : ℕ) (T : ℝ) :=
  en (wordLaw A n) (digit T (val A n l)) q

def Surplus (A : Alphabet α) (l q χ : ℝ) :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, exp (C*n) ≤ T →
    moment A l q n T ≤ exp (-((q-1)*χ+ε)*n)

lemma finer (A : Alphabet α) (hb : 1 < β) (hq : 1 < q)
    (n : ℕ) (T : ℝ) (ht : β^n ≤ T) :
    moment A β⁻¹ q n T ≤ 5^(q-1) * coarse A β q n := by
  have hu : 0 < β^n * amp β := mul_pos (by positivity) (amp_pos hb)
  have hv : β^n * amp β ≤ T := by
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) ht
    unfold amp; linarith [show 0 < β⁻¹ by positivity]
  refine (regrid hq (tip A β n) (fun x => T * val A n β⁻¹ x)
    (en_budget (wordLaw A n) (bin A β n) (by linarith : 0 < q))
    ((one_le_div hu).mpr hv) 0 ?_).en_le
  intro x
  rw [tip,block,← mul_assoc (β^n),zero_add,← mul_assoc,div_mul_cancel₀ _ hu.ne']

lemma near_rate (hb : 1 < β) (hq : 1 < q)
    (hh : log β ≤ Renyi.h A β⁻¹ q) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, β^n ≤ T →
      moment A β⁻¹ q n T ≤ exp (-((q-1)*log β-ε)*n) := by
  have hs := Free.exact_rate A hb hq
  rw [min_eq_left hh] at hs
  obtain ⟨D,_,hd⟩ := Slope.upper hs (half_pos he)
  filter_upwards [eventually_slope (half_pos he) (D+log (5^(q-1)))] with n hn T ht
  apply (finer A hb hq n T ht).trans
  rw [← log_le_iff_le_exp (mul_pos (by positivity) (coarse_pos ..)),
    log_mul (by positivity) (coarse_pos ..).ne']
  linarith [hd n]

lemma enlarge {a b : ℝ} (C : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, exp (D*n) ≤ T →
      exp (C*n) ≤ T*a ∧ exp (C*n) ≤ T*b := by
  let D := |C|+1
  have hu : 0 < D-C := by unfold D; linarith [le_abs_self C]
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [eventually_slope hu (-log a),eventually_slope hu (-log b)] with n hn hm T ht
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht ha.le)
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_mul (exp_pos _).ne' ha.ne',
      log_exp,log_exp]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hb.le)
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_mul (exp_pos _).ne' hb.ne',
      log_exp,log_exp]
    linarith

end
end Astra.Resolution
