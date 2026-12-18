import Renyi.OTilt

/-! # Interpolation using a truncation at two relative heights -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) {U q : ℝ} {f : Ω → ℝ}

def mid (q : ℝ) := 1/√((1/2:ℝ)^q)
lemma mid_pos (q : ℝ) : 0 < mid q := by unfold mid; positivity

lemma cut_at_mean (hq : 1 < q) (hu : 0 < U) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 1/2 + x^q/U^(q-1) + U*mid q * √(x^q) := by
  have hh := mid_pos q
  have hq0 := rpow_nonneg hx q
  rcases le_total U x with h|h
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by norm_num) ?_) (by positivity)
    rw [le_div_iff₀ (by positivity),power_step hx hq]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hu.le h (sub_nonneg.mpr hq.le)) hx
  rcases le_total x (1/2) with he|he
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg he (by positivity)) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) (h.trans ?_)
  rw [mul_assoc]
  apply le_mul_of_one_le_right hu.le
  rw [mid,one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact sqrt_le_sqrt (rpow_le_rpow (by norm_num) he (by linarith))

lemma interpolate_one (hq : 1 < q) (hu : 0 < U) (hf : ∀ x, 0 ≤ f x) (he : P.E f = 1) :
    1 ≤ (4/U^(q-1))*P.E (fun x => f x ^ q) +
      (4*U*mid q)^2 * (P.E (fun x => √(f x ^ q)))^2 := by
  have hh := P.mono fun x => cut_at_mean hq hu (hf x)
  rw [he,P.add,P.add,P.const,P.div,P.mul] at hh
  let A := P.E (fun x => f x ^ q)
  let M := P.E (fun x => √(f x ^ q))
  have ha : 0 ≤ A := P.nonneg fun x => rpow_nonneg (hf x) _
  change 1 ≤ 1/2 + A/U^(q-1) + U*mid q*M at hh
  change 1 ≤ 4/U^(q-1)*A + (4*U*mid q)^2 * M^2
  rw [← mul_pow,div_mul_eq_mul_div, mul_div_assoc]
  rcases le_total 1 (4*(A/U^(q-1))) with h|h
  · exact le_add_of_le_of_nonneg h (sq_nonneg _)
  exact le_add_of_nonneg_of_le (by positivity)
    (one_le_pow₀ (show 1 ≤ 4*U*mid q*M by linarith))

theorem interpolate (hq : 1 < q) (hu : 0 < U) (hf : ∀ x, 0 ≤ f x) :
    (P.E f)^q ≤ (4/U^(q-1))*P.E (fun x => f x ^ q) +
      (4*U*mid q)^2 * (P.E (fun x => √(f x ^ q)))^2 := by
  have ha := P.nonneg fun x => rpow_nonneg (hf x) q
  rcases (P.nonneg hf).eq_or_lt with h|h
  · rw [← h,zero_rpow (by linarith : q ≠ 0)]
    positivity
  have h1 := interpolate_one P hq hu (f := fun x => f x / P.E f)
    (fun x => div_nonneg (hf _) h.le) (by rw [P.div,div_self h.ne'])
  simp_rw [div_rpow (hf _) h.le,sqrt_div (rpow_nonneg (hf _) _),P.div,div_pow,
    sq_sqrt (rpow_nonneg h.le _)] at h1
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,one_le_div (by positivity)] at h1
  exact h1

end
end Astra.Orders
