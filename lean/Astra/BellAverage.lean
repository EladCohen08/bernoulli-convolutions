import Astra.Atomic

/-! # Averaging the prefix at a fixed point and moving between scales -/
open MeasureTheory Real Finset Filter
namespace Astra.Information
noncomputable section

def averageAt (x r : ℝ) (f : ℝ → ℝ) := ∫ y, bell y * f (x-r*y)

lemma avg_apply {F : TestLaw} (h : Atomic F) {u : ℝ → ℝ} (hu : Integrable u)
    (x : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    averageAt x r (smear F u s) =
      s⁻¹ * F (fun t => ∫ y, bell y * u ((x-t)/s - (r/s)*y)) := by
  let f := fun y t => bell y * u ((x-t)/s - (r/s)*y)
  have hi (t) : Integrable (fun y => f y t) := by
    apply ((hu.comp_sub_left ((x-t)/s)).comp_mul_left' (div_pos hr hs).ne').bdd_mul
      (c := 1) bell_cont.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (bell_pos _)]
    exact bell_le _
  have he (y) : bell y * smear F u s (x-r*y) = s⁻¹ * F (f y) := by
    unfold smear f testAt
    rw [h.const_mul,mul_left_comm]
    apply congrArg (fun v => s⁻¹ * (bell y * F v))
    ext t
    rw [show (x-r*y-t)/s = (x-t)/s-r/s*y by ring]
  unfold averageAt
  simp_rw [he, integral_const_mul,(h.integrate f hi).2]
  rfl

theorem average_lower {F : TestLaw} (h : Atomic F) {A : ℝ} (ha : 1 ≤ A)
    (he : ∀ x, bell x ≤ 2 * A^3 * (∫ y, bell y * phi (x-A*y)))
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    smear F bell s x ≤ 2*A^3 * averageAt x (A*s) (smear F phi s) := by
  have hA : 0 < A := by linarith
  rw [avg_apply h phi_int _ (by positivity) hs, mul_div_cancel_right₀ _ hs.ne',
    mul_left_comm,← h.const_mul]
  exact mul_le_mul_of_nonneg_left (h.mono (fun t => he _)) (by positivity)

theorem average_upper {F : TestLaw} (h : Atomic F) {A r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsub : r ≤ A*s) (x : ℝ) :
    averageAt x r (smear F bell s) ≤ (2 * π * (1 + A)) * smear F bell s x := by
  rw [avg_apply h bell_int _ hr hs,smear,mul_left_comm,← h.const_mul (2 * π * (1 + A))]
  exact mul_le_mul_of_nonneg_left
    (h.mono fun t => bell_bound (div_pos hr hs) ((div_le_iff₀ hs).mpr hsub) ((x-t)/s)) (by positivity)

lemma weighted_int {f : ℝ → ℝ} (hi : Integrable f) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => bell y * f (x-r*y)) := by
  apply ((hi.comp_sub_left x).comp_mul_left' hr.ne').bdd_mul
    (c := 1) bell_cont.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  exact bell_le _

theorem average_mono_sum {f g : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (s : Finset ℕ) (hf : Integrable f) (hg : Integrable g)
    (hu : ∀ i ∈ s, Integrable (u i))
    (h : ∀ x, f x ≤ g x + ∑ i ∈ s, u i x) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    averageAt x r f ≤ averageAt x r g + ∑ i ∈ s, averageAt x r (u i) := by
  have hi := fun i h => weighted_int (hu i h) x hr
  unfold averageAt
  rw [← integral_finsetSum s hi,← integral_add (weighted_int hg x hr)
    (integrable_finsetSum _ hi)]
  apply integral_mono (weighted_int hf x hr)
    ((weighted_int hg x hr).add (integrable_finsetSum _ hi))
  intro y
  simp only [Pi.add_apply, ← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (bell_pos _).le

lemma average_linear {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (x : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    averageAt x r (fun y => a*f y + b*g y) =
      a*averageAt x r f + b*averageAt x r g := by
  unfold averageAt
  simp_rw [mul_add,mul_left_comm (bell _) a, mul_left_comm (bell _) b,
    integral_add ((weighted_int hf x hr).const_mul a) ((weighted_int hg x hr).const_mul b),
    integral_const_mul]

end
end Astra.Information
#print axioms Astra.Information.average_upper
