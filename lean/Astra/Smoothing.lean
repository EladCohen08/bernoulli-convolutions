import Astra.Absolute
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Approximate identities with signed real kernels

We do not require positivity of the kernel. Summable differences along
any sequence of positive scales tending to zero suffice.
-/
open MeasureTheory Filter Finset
open scoped Topology
namespace Astra
noncomputable section

def smooth (μ : Measure ℝ) (k : ℝ → ℝ) (r x : ℝ) :=
  ∫ y, r⁻¹ * k ((x - y) / r) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {k f : ℝ → ℝ}

private theorem integrable_kernel (hk : Continuous k) (hi : Integrable k)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => r⁻¹ * k ((p.2 - p.1) / r)) (μ.prod volume) := by
  let K := fun z => r⁻¹ * k (z / r)
  have hK := ((integrable_comp_div_iff k hr.ne').mpr hi).const_mul r⁻¹
  apply (integrable_prod_iff (by fun_prop)).mpr
  refine ⟨Eventually.of_forall (fun x => hK.comp_sub_right x), ?_⟩
  change Integrable (fun x => ∫ y, ‖K (y - x)‖) μ
  simp_rw [integral_sub_right_eq_self (fun z => ‖K z‖)]
  exact integrable_const _

theorem integrable_smooth (hk : Continuous k) (hi : Integrable k)
    {r : ℝ} (hr : 0 < r) : Integrable (smooth μ k r) :=
  (integrable_kernel (μ := μ) hk hi hr).integral_prod_right

private theorem scale_identity (f k : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ x, f x * (r⁻¹ * k ((x - y) / r))) = ∫ z, f (r * z + y) * k z := by
  let g := fun z => f (r * z + y) * k z
  calc
    _ = ∫ x, r⁻¹ * g ((x - y) / r) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold g
      rw [mul_div_cancel₀ _ hr.ne', sub_add_cancel]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun z => g (z / r)),
        Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

theorem weak_smooth (hk : Continuous k) (hi : Integrable k) (hm : (∫ z, k z) = 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n => ∫ x, f x * smooth μ k (r n) x)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  let F (u : ℝ) (p : ℝ × ℝ) := f (u * p.2 + p.1) * k p.2
  have hK : Integrable (fun p : ℝ × ℝ => k p.2) (μ.prod volume) := by
    exact (integrable_prod_iff (by fun_prop)).mpr
      ⟨Eventually.of_forall fun _ => hi, integrable_const (∫ y, ‖k y‖)⟩
  have hiF (u : ℝ) : Integrable (F u) (μ.prod volume) :=
    hK.bdd_mul (f := fun p => f (u * p.2 + p.1)) (by fun_prop)
      (Eventually.of_forall fun _ => hb _)
  have hid (u : ℝ) (hu : 0 < u) :
      (∫ x, f x * smooth μ k u x) = ∫ p, F u p ∂μ.prod volume := by
    have hmul := (integrable_kernel (μ := μ) hk hi hu).bdd_mul
      (f := fun p => f p.2) (by fun_prop) (Eventually.of_forall fun _ => hb _)
    unfold smooth
    simp_rw [← integral_const_mul]
    rw [← integral_integral_swap (f := fun y x => f x * (u⁻¹ * k ((x - y) / u))) hmul,
      integral_prod _ (hiF u)]
    simp_rw [scale_identity f k hu]
    rfl
  have hzero : (∫ p, F 0 p ∂μ.prod volume) = ∫ y, f y ∂μ := by
    rw [integral_prod _ (hiF 0)]
    simp [F, integral_const_mul, hm]
  simp_rw [fun n => hid _ (hr n), ← hzero]
  apply tendsto_integral_of_dominated_convergence (fun p => ‖k p.2‖)
    (fun n => (hiF _).aestronglyMeasurable) hK.norm
  · intro n
    filter_upwards with p
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  · filter_upwards with p
    exact (show Continuous (fun u => F u p) by unfold F; fun_prop).continuousAt.tendsto.comp ht

/-- Absolute continuity from summable increments of smoothed measures. -/
theorem ac_of_smooth (hk : Continuous k) (hi : Integrable k) (hm : (∫ z, k z) = 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (hs : Summable fun n => ∫ x, |smooth μ k (r (n+1)) x - smooth μ k (r n) x|) :
    μ ≪ volume := by
  let u := fun n => smooth μ k (r n)
  have hu (n : ℕ) : Integrable (u n) := integrable_smooth hk hi (hr n)
  let g : ℕ → ℝ → ℝ
    | 0 => u 0
    | n+1 => u (n+1) - u n
  apply ac_of_bands g
  · rintro (_ | n)
    · exact hu 0
    · exact (hu (n+1)).sub (hu n)
  · exact (summable_nat_add_iff 1).mp hs
  intro f hf h0 h1
  have hb (x : ℝ) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact h1 x
  have hfint (n : ℕ) : Integrable (fun x => f x * u n x) :=
    (hu n).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hb)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (weak_smooth (μ := μ) hk hi hm hr ht hf hb).congr fun n => ?_
  have he (j : ℕ) : (∫ x, f x * g (j+1) x) =
      (∫ x, f x * u (j+1) x) - (∫ x, f x * u j x) := by
    simp only [g, Pi.sub_apply, mul_sub, integral_sub (hfint (j+1)) (hfint j)]
  rw [sum_range_succ']
  simp_rw [he]
  rw [sum_range_sub (fun j => ∫ x, f x * u j x), sub_add_cancel]

end
end Astra
#print axioms Astra.weak_smooth
#print axioms Astra.ac_of_smooth
