import Astra.Plancherel

/-! # Bounded integrable functions and averages of translates

These functions need no smoothness after clipping. Their pointwise
representatives are measurable, so translations under an integral
can be evaluated at every point.
-/
open MeasureTheory Filter Real FourierTransform
namespace Astra.Analysis
noncomputable section

def mass (f : ℝ → ℝ) := ∫ x, |f x|

structure Signal (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  int : Integrable f
  bounded : ∃ B : ℝ, ∀ x, |f x| ≤ B

variable {f g : ℝ → ℝ}

lemma Signal.sub (hf : Signal f) (hg : Signal g) : Signal (f-g) := by
  obtain ⟨a,ha⟩ := hf.bounded
  obtain ⟨b,hb⟩ := hg.bounded
  exact ⟨hf.meas.sub hg.meas,hf.int.sub hg.int,_,fun x =>
    (abs_sub _ _).trans (add_le_add (ha x) (hb x))⟩

lemma Signal.add (hf : Signal f) (hg : Signal g) : Signal (f+g) := by
  obtain ⟨a,ha⟩ := hf.bounded
  obtain ⟨b,hb⟩ := hg.bounded
  exact ⟨hf.meas.add hg.meas,hf.int.add hg.int,_,fun x =>
    (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

lemma Signal.mul (hf : Signal f) (a : ℝ) : Signal (fun x => a*f x) := by
  obtain ⟨b,hb⟩ := hf.bounded
  exact ⟨measurable_const.mul hf.meas,hf.int.const_mul _,|a| * b,fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)⟩

lemma mass_sub (hf : Signal f) (hg : Signal g) : mass (f-g) ≤ mass f + mass g := by
  unfold mass
  rw [← integral_add hf.int.abs hg.int.abs]
  exact integral_mono (hf.sub hg).int.abs (hf.int.abs.add hg.int.abs) fun _ => abs_sub _ _

lemma mass_add (hf : Signal f) (hg : Signal g) : mass (f+g) ≤ mass f + mass g := by
  unfold mass
  rw [← integral_add hf.int.abs hg.int.abs]
  exact integral_mono (hf.add hg).int.abs (hf.int.abs.add hg.int.abs) fun _ => abs_add_le _ _

lemma mass_nonneg (f : ℝ → ℝ) : 0 ≤ mass f := integral_nonneg (fun _ => abs_nonneg _)

def cx (f : ℝ → ℝ) : ℝ → ℂ := fun x => f x

lemma Signal.square (hf : Signal f) : Integrable (fun x => f x ^ 2) := by
  obtain ⟨B,hB⟩ := hf.bounded
  simp only [sq]
  exact hf.int.bdd_mul hf.meas.aestronglyMeasurable (c := B)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

lemma Signal.lp (hf : Signal f) : MemLp (cx f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (μ := volume) (show Integrable (cx f) from hf.int.ofReal).aestronglyMeasurable).mpr
  simp only [cx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact hf.square

lemma real_multiplier {δ : ℝ} (hf : Signal f) (hg : Signal g)
    (h : ∀ t, ‖𝓕 (cx g) t‖ ≤ δ * ‖𝓕 (cx f) t‖) :
    (∫ x, g x^2) ≤ δ^2 * ∫ x, f x^2 := by
  have he := multiplier (show Integrable (cx f) from hf.int.ofReal)
    (show Integrable (cx g) from hg.int.ofReal) hf.lp hg.lp h
  simpa only [cx,Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

def mix (μ : Measure ℝ) (w : ℝ → ℝ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, w y * f (x-s*y) ∂μ

variable {μ : Measure ℝ} {w : ℝ → ℝ} {s : ℝ}

lemma mix_int (hf : Signal f) (hw : Integrable w μ) (x s : ℝ) :
    Integrable (fun y => w y * f (x-s*y)) μ := by
  obtain ⟨B,hB⟩ := hf.bounded
  exact hw.mul_bdd (hf.meas.comp (show Measurable (fun y => x-s*y) by fun_prop)).aestronglyMeasurable
    (c := B) (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB _)

lemma mix_prod (hf : Signal f) (hw : Integrable w μ) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ => w p.1 * f (p.2-s*p.1)) (μ.prod volume) := by
  apply (integrable_prod_iff (hw.aestronglyMeasurable.comp_fst.mul
    (hf.meas.comp (show Measurable (fun p : ℝ × ℝ => p.2-s*p.1) by fun_prop)).aestronglyMeasurable)).mpr
  refine ⟨Eventually.of_forall (fun y => (hf.int.comp_sub_right (s*y)).const_mul (w y)),?_⟩
  change Integrable (fun y => ∫ x, ‖w y * f (x-s*y)‖) μ
  simp_rw [Real.norm_eq_abs,abs_mul, integral_const_mul,integral_sub_right_eq_self (fun t => |f t|)]
  exact hw.abs.mul_const _

variable [SFinite μ]

lemma signal_mix (hf : Signal f) (hw : Integrable w μ) (hm : Measurable w) (s : ℝ) :
    Signal (mix μ w s f) := by
  obtain ⟨B,hB⟩ := hf.bounded
  refine ⟨?_,(mix_prod hf hw s).integral_prod_right, (∫ y, |w y| ∂μ) * B, fun x => ?_⟩
  · have ht : Measurable (fun p : ℝ × ℝ => w p.1 * f (p.2-s*p.1)) :=
      (hm.comp measurable_fst).mul (hf.meas.comp (by fun_prop))
    exact (ht.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  rw [← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.abs.mul_const _) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

lemma mass_mix (hf : Signal f) (hw : Integrable w μ) (hm : Measurable w) (s : ℝ) :
    mass (mix μ w s f) ≤ (∫ y, |w y| ∂μ) * mass f := by
  have hi := (mix_prod hf hw s).abs
  refine (integral_mono (signal_mix hf hw hm s).int.abs hi.integral_prod_right
    (fun x => by
      simpa only [mix, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun y => w y * f (x-s*y))))).trans_eq ?_
  rw [← integral_integral_swap (f := fun y x => |w y * f (x-s*y)|) hi]
  simp only [abs_mul,integral_const_mul,integral_sub_right_eq_self (fun x => |f x|),
    integral_mul_const,mass]

end
end Astra.Analysis
