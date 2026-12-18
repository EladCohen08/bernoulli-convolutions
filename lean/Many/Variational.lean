import Many.Gain
import Many.Tail
import Overlap.Full

open MeasureTheory Filter Topology Real Finset
open scoped Classical ENNReal
namespace Astra.Many
open Information
open Overlap (observed excluded_budget volume_affine)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

/-- A bounded measurable test on the whole line. -/
def BM (F : ℝ → ℝ) := Measurable F ∧ ∃ M, ∀ x, ‖F x‖ ≤ M

lemma BM.integrable {F : ℝ → ℝ} (h : BM F) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨hf,M,hb⟩ := h
  exact (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

lemma BM.means {F : ℝ → ℝ} (h : BM F) (lam : ℝ) (n : ℕ) :
    BM (fun t => meanAt A lam n t F) := by
  obtain ⟨hf,M,hb⟩ := h
  constructor
  · unfold meanAt extend
    fun_prop
  refine ⟨M,fun t => ?_⟩
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ x, (letters A n).wt x * M := by
      apply sum_le_sum
      intro x _
      simp only [norm_mul,Real.norm_of_nonneg (positive A n x).le]
      exact mul_le_mul_of_nonneg_left (hb _) (positive A n x).le
    _ = _ := by rw [← sum_mul,Tensor.Law.mass_one,one_mul]


variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem stationary (hl : 0 < lam) (hl' : lam < 1) (n : ℕ)
    {F : ℝ → ℝ} (h : BM F) :
    (∫ t, meanAt A lam n t F ∂law A lam) = ∫ x, F x ∂law A lam := by
  have hi := h.integrable (law A lam)
  rw [concat A hl hl' n] at hi
  conv_rhs => rw [concat A hl hl' n, integral_conv hi]
  let f (y : ℝ) := prefixTest A lam n (fun z => F (y+z))
  have he (y : ℝ) : (∫ z, F (y+z) ∂(seqLaw A).map (partialSum A lam n)) = f y :=
    prefix_integral A lam n (fun z => F (y+z)) (h.1.comp (by fun_prop))
  simp_rw [he]
  have hf : Measurable f := by
    have hm := h.1
    unfold f prefixTest Tensor.Law.mean
    fun_prop
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with t
  unfold f prefixTest Tensor.Law.mean meanAt extend
  exact sum_congr rfl fun x _ => by rw [add_comm]

theorem entropy_step (hl : 0 < lam) (hl' : lam < 1) {m : ℕ} (u v : Word α m)
    (n : ℕ) (he : ∀ x y : Word α n,
      val A m lam u + lam^m * val A n lam x ≠ val A m lam v + lam^m * val A n lam y)
    (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hf : BM (fun x => log (g x)))
    (hc : BM (cost A lam u v g)) :
    entropy A lam n + (m * log lam⁻¹ + 1 -
      ∫ x, cost A lam u v g x ∂law A lam) ≤ entropy A lam (m+n) := by
  let μ := law A lam
  have hi := (hf.means A lam n).integrable μ
  have hj := (hf.means A lam (m+n)).integrable μ
  have hk := (hc.means A lam (m+n)).integrable μ
  have h := integral_mono ((integrable_const _).add ((integrable_const _).add hi))
    (((integrable_const _).add hj).add hk) (fun t => finite_gain A hl u v n he t g hg)
  have hL := (integrable_const (entropy A lam n)).add hi
  have hR := (integrable_const (entropy A lam (m+n))).add hj
  simp only [Pi.add_def] at hL hR h
  rw [integral_add (integrable_const _) hL,integral_add (integrable_const _) hi,
    integral_add hR hk,integral_add (integrable_const _) hj] at h
  simp only [μ,integral_const, probReal_univ,one_smul, stationary A hl hl' _ hf,
    stationary A hl hl' _ hc,log_pow] at h
  rw [log_inv]
  linarith only [h]

theorem rate_test (hl : 0 < lam) (hl' : lam < 1) {m : ℕ} (hm : 0 < m) (u v : Word α m)
    (he : ∀ n (x y : Word α n),
      val A m lam u + lam^m * val A n lam x ≠ val A m lam v + lam^m * val A n lam y)
    (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hf : BM (fun x => log (g x)))
    (hc : BM (cost A lam u v g)) :
    m * log lam⁻¹ + 1 - (∫ x, cost A lam u v g x ∂law A lam)
      ≤ m * rate A lam := by
  let d := m * log lam⁻¹ + 1 - (∫ x, cost A lam u v g x ∂law A lam)
  have hh (k : ℕ) : k * d ≤ entropy A lam (k*m) := by
    induction k with
    | zero => simpa using entropy_nonneg A lam 0
    | succ k ih =>
      rw [Nat.succ_mul,add_comm (k*m),Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left ih d).trans (entropy_step A hl hl' u v _ (he _) g hg hf hc)
  have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply ge_of_tendsto ((entropy_limit A lam).comp ht |>.const_mul (m:ℝ))
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,Nat.cast_mul]
  have hk' : 0 < (k:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (hh k) hm'.le]

end
end Astra.Many
#print axioms Astra.Many.rate_test
