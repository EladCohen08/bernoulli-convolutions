import Renyi.Atoms
import Many.Variational

/-! # Density disintegration at exact atoms

The sum of the branch densities is the density of the full law,
almost everywhere. No separation condition is imposed.
-/

open MeasureTheory Real Finset Filter
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

def density (μ : Measure ℝ) (x : ℝ) := (μ.rnDeriv volume x).toReal

def HasDensityIn (μ : Measure ℝ) (q : ℝ) : Prop :=
  μ ≪ volume ∧ MemLp (density μ) (ENNReal.ofReal q) volume

lemma density_nn (μ : Measure ℝ) (x : ℝ) : 0 ≤ density μ x :=
  ENNReal.toReal_nonneg

lemma density_meas (μ : Measure ℝ) : Measurable (density μ) :=
  (μ.measurable_rnDeriv volume).ennreal_toReal

lemma density_int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (density μ) :=
  Measure.integrable_toReal_rnDeriv

lemma density_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (ha : μ ≪ volume) :
    (∫ x, density μ x) = 1 :=
  (Measure.integral_toReal_rnDeriv ha).trans probReal_univ

lemma density_power {μ : Measure ℝ} {q : ℝ} (hq : 0 < q) (hf : HasDensityIn μ q) :
    Integrable (fun x => density μ x ^ q) := by
  simpa only [ENNReal.toReal_ofReal hq.le,Real.norm_of_nonneg (density_nn μ _)]
    using hf.2.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top

lemma transform (f : ℝ → ℝ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x, f ((x-a)/s) = s * ∫ x, f x := by
  rw [show (∫ x, f ((x-a)/s)) = ∫ x, f (x/s) by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x => f (x/s)) (-a)]
  rw [Measure.integral_comp_div,smul_eq_mul,abs_of_pos hs]

lemma transform_test (f F : ℝ → ℝ) (a w : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, w/s * f ((x-a)/s) * F x) = ∫ y, f y * (w * F (a+s*y)) := by
  have he (x : ℝ) : w/s * f ((x-a)/s) * F x =
      s⁻¹ * (f ((x-a)/s) * (w * F (a+s*((x-a)/s)))) := by
    rw [mul_div_cancel₀ _ hs.ne',add_sub_cancel]
    ring
  simp_rw [he]
  rw [integral_const_mul,transform (fun y => f y * (w * F (a+s*y))) a hs,
    inv_mul_cancel_left₀ hs.ne']

variable {α : Type} [Fintype α] [MeasurableSpace α]
    (A : Alphabet α) {l : ℝ}

def G (l : ℝ) (n : ℕ) (a x : ℝ) :=
  weight A l n a / l^n * density (law A l) ((x-a)/l^n)

lemma G_nn (hl : 0 < l) {n : ℕ} {a : ℝ} (ha : a ∈ atoms A l n) (x : ℝ) :
    0 ≤ G A l n a x :=
  mul_nonneg (div_pos (weight_pos A l ha) (pow_pos hl _)).le (density_nn _ _)

lemma G_int (hl : 0 < l) (n : ℕ) (a : ℝ) :
    Integrable (G A l n a) :=
  (((density_int (law A l)).comp_div (pow_pos hl n).ne').comp_sub_right a).const_mul _

variable [MeasurableSingletonClass α]

theorem test_sum (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume)
    (n : ℕ) {F : ℝ → ℝ} (hf : BM F) :
    (∫ x, (∑ a ∈ atoms A l n, G A l n a x) * F x) =
    ∫ x, density (law A l) x * F x := by
  obtain ⟨hF,M,hM⟩ := hf
  have h (a : ℝ) : Integrable (fun x => G A l n a x * F x) :=
    (G_int A hl n a).mul_bdd hF.aestronglyMeasurable (Eventually.of_forall hM)
  have h' (a : ℝ) :
      Integrable (fun y => density (law A l) y * (weight A l n a * F (a+l^n*y))) := by
    have hj : Measurable (fun y => F (a+l^n*y)) := hF.comp (by fun_prop)
    simpa only [mul_left_comm] using
      ((density_int (law A l)).mul_bdd hj.aestronglyMeasurable
        (Eventually.of_forall (fun y => hM (a+l^n*y)))).const_mul (weight A l n a)
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun a _ => h a)]
  simp_rw [G,transform_test _ _ _ _ (pow_pos hl n)]
  rw [← integral_finsetSum _ (fun a _ => h' a)]
  simp_rw [← mul_sum,grouped A l n (fun a => F (a+l^n*_))]
  unfold density
  rw [integral_toReal_rnDeriv_mul ha,integral_toReal_rnDeriv_mul ha]
  exact stationary A hl hu n ⟨hF,M,hM⟩

theorem sum_G (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume) (n : ℕ) :
    (fun x => ∑ a ∈ atoms A l n, G A l n a x) =ᵐ[volume] density (law A l) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (integrable_finsetSum _ (fun a _ => G_int A hl n a)).integrableOn)
    (fun _ _ _ => (density_int _).integrableOn)
  intro s hs _
  let F : ℝ → ℝ := s.indicator (fun _ => 1)
  have hF : BM F := by
    refine ⟨measurable_const.indicator hs,1,fun x => ?_⟩
    by_cases hx : x ∈ s <;> simp [F,hx]
  have he (f : ℝ → ℝ) : (∫ x, f x * F x) = ∫ x in s, f x := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ s <;> simp [F,hx])
  rw [← he,← he]
  exact test_sum A hl hu ha n hF

end
end Astra.Renyi
#print axioms Astra.Renyi.sum_G
