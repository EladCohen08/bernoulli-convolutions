import Astra.IndependentPairs

/-! # An annular Fourier estimate for a fair step

Center a pair at its midpoint. The multiplier is then real, and a
step whose length lies in [a,b] contracts the entire annulus by a
uniform factor strictly below one.
-/
open MeasureTheory Real
namespace Astra.Information
noncomputable section

def symAvg (d : ℝ) (u : ℝ → ℝ) (x : ℝ) := (u (x - d/2) + u (x + d/2)) / 2

def wave (x t : ℝ) := Complex.exp ((2 * π * t * x : ℝ) * Complex.I)

lemma wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_avg (x d t : ℝ) :
    wave x t * (cos (π*d*t) : ℂ) = (wave (x - d/2) t + wave (x + d/2) t) / 2 := by
  unfold wave
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [mul_div_assoc',mul_add, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg (fun z : ℂ => z / 2)
  rw [add_comm]
  exact congrArg₂ (· + ·) (congrArg Complex.exp (by ring)) (congrArg Complex.exp (by ring))

/-- A real kernel represented by a spectrum of L¹ norm at most M. -/
def Annular (M : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℂ, Integrable g ∧ (∫ t, ‖g t‖) ≤ M ∧
    (∀ t, g t ≠ 0 → |t| ∈ Set.Icc (1/2:ℝ) 16) ∧
    ∀ x, (u x : ℂ) = ∫ t, wave x t * g t

lemma wave_integrable (x : ℝ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun t => wave x t * g t) := by
  apply hg.bdd_mul (f := wave x) (by unfold wave; fun_prop)
  exact Filter.Eventually.of_forall fun t => (wave_norm x t).le

lemma Annular.bound {M : ℝ} {u : ℝ → ℝ} (h : Annular M u) (x : ℝ) : |u x| ≤ M := by
  obtain ⟨g,hg,hM,_,he⟩ := h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact le_trans (norm_integral_le_of_norm_le hg.norm
    (Filter.Eventually.of_forall fun t => by simp [wave_norm])) hM

def contraction (a : ℝ) := cos (π * a / 2)

theorem contraction_range {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/64) :
    contraction a ∈ Set.Ioo (0:ℝ) 1 := by
  unfold contraction
  have hm := mul_le_mul_of_nonneg_left ha' pi_pos.le
  constructor
  · exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,mul_pos pi_pos ha], by linarith [pi_pos]⟩
  rw [← cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)

theorem cos_bound {a d t : ℝ} (ha : 0 < a) (hd : d ∈ Set.Icc a (1/64))
    (ht : |t| ∈ Set.Icc (1/2:ℝ) 16) : |cos (π*d*t)| ≤ contraction a := by
  have hd0 := ha.trans_le hd.1
  have h1 : a / 2 ≤ d * |t| := by
    have := mul_le_mul hd.1 ht.1 (by norm_num) hd0.le
    linarith
  have h2 : d * |t| ≤ 1/4 := by
    have := mul_le_mul hd.2 ht.2 (abs_nonneg _) (by norm_num)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 pi_pos.le
  rw [← cos_abs, abs_mul, abs_of_pos (mul_pos pi_pos hd0), mul_assoc,
    abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,show 0 ≤ π * (d*|t|) by positivity],
      by linarith [pi_pos]⟩)]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (by linarith [mul_le_mul_of_nonneg_left h1 pi_pos.le])

theorem Annular.step {M a d : ℝ} {u : ℝ → ℝ} (h : Annular M u)
    (ha : 0 < a) (hd : d ∈ Set.Icc a (1/64)) :
    Annular (contraction a * M) (symAvg d u) := by
  obtain ⟨g,hg,hM,hs,he⟩ := h
  let v := fun t => (cos (π*d*t) : ℂ) * g t
  have hi : Integrable v := by
    apply hg.bdd_mul (f := fun t => (cos (π*d*t) : ℂ)) (by fun_prop) (c := 1)
    filter_upwards with t
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_cos_le_one _
  have hc := (contraction_range ha (hd.1.trans hd.2)).1
  refine ⟨v,hi,?_,fun t ht => hs t (right_ne_zero_of_mul ht),?_⟩
  · refine le_trans (b := ∫ t, contraction a * ‖g t‖)
      (integral_mono hi.norm (hg.norm.const_mul _) ?_) ?_
    · intro t
      dsimp only [v]
      by_cases h : g t = 0
      · simp [h]
      rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (cos_bound ha hd (hs t h)) (norm_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM hc.le
  intro x
  unfold symAvg
  push_cast
  rw [he,he,← integral_add (wave_integrable _ hg) (wave_integrable _ hg),← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  unfold v
  rw [← mul_assoc,wave_avg]
  ring

end
end Astra.Information
#print axioms Astra.Information.Annular.step
