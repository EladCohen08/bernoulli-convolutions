import Overlap.Gain

/-! # A variational lower bound for the entropy rate -/
open MeasureTheory Real Finset Filter Topology
namespace Astra.Overlap
open Information Density
noncomputable section
variable {p lam : ℝ} (hp : 0 < p) (hu : p < 1)

/-- A bounded measurable test on the whole line. -/
def BM (F : ℝ → ℝ) := Measurable F ∧ ∃ M, ∀ x, ‖F x‖ ≤ M

lemma BM.integrable {F : ℝ → ℝ} (h : BM F) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨hf,M,hb⟩ := h
  exact (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

lemma BM.means {F : ℝ → ℝ} (h : BM F) (lam : ℝ) (n : ℕ) :
    BM (fun t => meanAt hp hu lam n t F) := by
  obtain ⟨hf,M,hb⟩ := h
  constructor
  · unfold meanAt extend
    fun_prop
  refine ⟨M,fun t => ?_⟩
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ x, (coin n p hp hu).wt x * M := by
      apply sum_le_sum
      intro x _
      simp only [norm_mul,Real.norm_of_nonneg (positive hp hu n x).le]
      exact mul_le_mul_of_nonneg_left (hb _) (positive hp hu n x).le
    _ = _ := by rw [← sum_mul,Tensor.Law.mass_one,one_mul]

theorem stationary (hl : 0 < lam) (hl' : lam < 1) (n : ℕ)
    {F : ℝ → ℝ} (h : BM F) :
    (∫ t, meanAt hp hu lam n t F ∂bernoulliConv lam p) = ∫ x, F x ∂bernoulliConv lam p := by
  have hi := h.integrable (bernoulliConv lam p)
  rw [Analysis.concat hl hl' hp hu n] at hi
  conv_rhs => rw [Analysis.concat hl hl' hp hu n, integral_conv hi]
  let f (y : ℝ) := prefixLaw hp hu lam n (fun z => F (y+z))
  have he (y : ℝ) : (∫ z, F (y+z) ∂(bitsMeasure p).map (partSum lam n)) = f y :=
    prefix_integral hp hu lam n (fun z => F (y+z)) (h.1.comp (by fun_prop))
  simp_rw [he]
  have hf : Measurable f := by
    have hm := h.1
    unfold f prefixLaw Tensor.Law.mean
    fun_prop
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with t
  unfold f prefixLaw Tensor.Law.mean meanAt extend
  exact sum_congr rfl fun x _ => by rw [add_comm]

theorem entropy_step (hl : 0 < lam) (hl' : lam < 1) {m : ℕ} (u v : Word m)
    (n : ℕ) (he : ∀ x y : Word n,
      value m lam u + lam^m * value n lam x ≠ value m lam v + lam^m * value n lam y)
    (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hf : BM (fun x => log (g x)))
    (hc : BM (cost hp hu lam u v g)) :
    entropy hp hu lam n + (m * log lam⁻¹ + 1 -
      ∫ x, cost hp hu lam u v g x ∂bernoulliConv lam p) ≤ entropy hp hu lam (m+n) := by
  let μ := bernoulliConv lam p
  have hi := (hf.means hp hu lam n).integrable μ
  have hj := (hf.means hp hu lam (m+n)).integrable μ
  have hk := (hc.means hp hu lam (m+n)).integrable μ
  have h := integral_mono ((integrable_const _).add ((integrable_const _).add hi))
    (((integrable_const _).add hj).add hk) (fun t => finite_gain hp hu hl u v n he t g hg)
  have hL := (integrable_const (entropy hp hu lam n)).add hi
  have hR := (integrable_const (entropy hp hu lam (m+n))).add hj
  simp only [Pi.add_def] at hL hR h
  rw [integral_add (integrable_const _) hL,integral_add (integrable_const _) hi,
    integral_add hR hk,integral_add (integrable_const _) hj] at h
  simp only [μ,integral_const, probReal_univ,one_smul, stationary hp hu hl hl' _ hf,
    stationary hp hu hl hl' _ hc,log_pow] at h
  rw [log_inv]
  linarith only [h]

theorem rate_test (hl : 0 < lam) (hl' : lam < 1) {m : ℕ} (hm : 0 < m) (u v : Word m)
    (he : ∀ n (x y : Word n),
      value m lam u + lam^m * value n lam x ≠ value m lam v + lam^m * value n lam y)
    (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hf : BM (fun x => log (g x)))
    (hc : BM (cost hp hu lam u v g)) :
    m * log lam⁻¹ + 1 - (∫ x, cost hp hu lam u v g x ∂bernoulliConv lam p)
      ≤ m * rate hp hu lam := by
  let d := m * log lam⁻¹ + 1 - (∫ x, cost hp hu lam u v g x ∂bernoulliConv lam p)
  have hh (k : ℕ) : k * d ≤ entropy hp hu lam (k*m) := by
    induction k with
    | zero => simpa using entropy_nonneg hp hu lam 0
    | succ k ih =>
      rw [Nat.succ_mul,add_comm (k*m),Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left ih d).trans (entropy_step hp hu hl hl' u v _ (he _) g hg hf hc)
  have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply ge_of_tendsto ((entropy_limit hp hu lam).comp ht |>.const_mul (m:ℝ))
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,Nat.cast_mul]
  have hk' : 0 < (k:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (hh k) hm'.le]

end
end Astra.Overlap
#print axioms Astra.Overlap.rate_test
