import Astra.TailCap
import Astra.PrefixClip

/-! # Summing the localized estimates

Write the good part as a bounded multiplier times its positive
envelope. Distribute that multiplier across the atoms of the prefix.
This permits summation with no dependence on the number of atoms.
-/
open MeasureTheory Filter
namespace Astra.Analysis
noncomputable section
open Astra.Information

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : TestLaw} {f : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
lemma high_scale (a H r : ℝ) :
    high μ H r (fun t => a*f t) = fun t => a * high μ H r f t := by
  have he (ν : Measure ℝ) (w : ℝ → ℝ) (s : ℝ) (g : ℝ → ℝ) :
      mix ν w s (fun t => a*g t) = fun t => a * mix ν w s g t := by
    ext x
    unfold mix
    simp_rw [mul_left_comm (w _) a,integral_const_mul]
  unfold high
  rw [he]
  have hs : (fun t => a*f t) - (fun t => a * mix volume phi (2*r) f t) =
      fun t => a * (f - mix volume phi (2*r) f) t := by ext t; simp [mul_sub]
  rw [hs,he]

lemma mass_scale {a : ℝ} (ha : 0 ≤ a) :
    mass (fun t => a*f t) = a * mass f := by
  simp only [mass,abs_mul,abs_of_nonneg ha,integral_const_mul]

lemma smear_bound (hF : Atomic F) {s : ℝ} (hs : 0 < s) {u : ℝ → ℝ} {B : ℝ}
    (hb : ∀ t, |u t| ≤ B) (x : ℝ) : |smear F u s x| ≤ s⁻¹ * (B * F 1) := by
  unfold smear
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor
  · rw [← neg_mul,← hF.const_mul]
    exact hF.mono fun t => by rw [Pi.one_apply,mul_one]; exact (abs_le.mp (hb _)).1
  rw [← hF.const_mul]
  exact hF.mono fun t => by rw [Pi.one_apply,mul_one]; exact (abs_le.mp (hb _)).2

theorem masked (hF : Atomic F) {S r P : ℝ} (hs : 0 < S) (hr : 0 < r)
    (hrs : r ≤ S) (hp : 0 < P)
    {m : ℝ → ℝ} (hm : Measurable m) (hm' : ∀ x, |m x| ≤ P)
    {B H V : ℝ} (hB : ∀ᵐ y ∂μ, |y| ≤ B) (hH : 0 < H) (hHS : H ≤ 2*S)
    (hv : 1 ≤ V) (he : SmallTail μ H r V) :
    let g := fun x => m x * smear F bell S x
    Signal g ∧ mass (high μ H r g) ≤ (2 * envelopeCost B + 1) * Real.pi / V * P * F 1 := by
  induction hF with
  | zero =>
    simp only [smear, Pi.zero_apply,mul_zero]
    have hh : high μ H r (fun _ => 0) = 0 := by ext x; simp [high,mix]
    rw [hh]
    exact ⟨⟨measurable_const,integrable_zero _ _ _,0, by simp⟩,by simp [mass]⟩
  | point t =>
    have hh : Signal (fun x => m x * profile S t x) := by
      refine ⟨hm.mul (smear_cont _ (.point t) bell_cont S).measurable,
        (profile_int hs t).bdd_mul hm.aestronglyMeasurable (c := P)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hm' _), P*S⁻¹,?_⟩
      intro x
      rw [abs_mul,abs_of_nonneg (profile_pos hs _ _)]
      exact mul_le_mul (hm' _) (mul_le_of_le_one_right (by positivity) (bell_le _))
        (profile_pos hs _ _) hp.le
    refine ⟨hh,?_⟩
    rw [show atom t 1 = 1 from rfl,mul_one]
    refine component_mass (t := t) hh hs hr hrs hp (fun x => ?_) hB hH hHS hv he
    rw [abs_mul,abs_of_nonneg (profile_pos hs _ _)]
    exact mul_le_mul_of_nonneg_right (hm' _) (profile_pos hs _ _)
  | @add F G _ _ ih ih' =>
    have hid : (fun x => m x * smear (F+G) bell S x) =
        (fun x => m x * smear F bell S x) + (fun x => m x * smear G bell S x) := by
      ext x; simp [smear,mul_add]
    dsimp only
    rw [hid,high_add ih.1 ih'.1,Pi.add_apply,mul_add]
    exact ⟨ih.1.add ih'.1,(mass_add (signal_high ih.1 _ _) (signal_high ih'.1 _ _)).trans
      (add_le_add ih.2 ih'.2)⟩
  | @scale F a ha _ ih =>
    have hid : (fun x => m x * smear (a • F) bell S x) =
        (fun x => a * (m x * smear F bell S x)) := by ext x; simp [smear]; ring
    dsimp only
    rw [hid,high_scale,mass_scale ha,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a]
    exact ⟨ih.1.mul a,mul_le_mul_of_nonneg_left ih.2 ha⟩

end
end Astra.Analysis
#print axioms Astra.Analysis.masked
