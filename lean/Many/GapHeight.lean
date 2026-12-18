import Many.Local

/-! # Height of a normalized difference compatible with an exact overlap -/
open NumberField Height Real Finset
open scoped Classical
namespace Astra.Many.Gaps
noncomputable section
variable {α K : Type} [Fintype α] [Field K] [NumberField K] (d : α → K) (x : K)

def unitCount : ℕ :=
  ∑ w : InfinitePlace K, if w x = 1 then w.mult else 0

def digitCost (w : AbsoluteValue K ℝ) :=
  ∑ ij : α × α, log⁺ (w (d ij.1 - d ij.2))

omit [NumberField K] in
lemma cost_nonneg (w : AbsoluteValue K ℝ) : 0 ≤ digitCost d w :=
  sum_nonneg fun _ _ => posLog_nonneg

omit [NumberField K] in
lemma cost_bound (w : AbsoluteValue K ℝ) (i j : α) :
    w (d i - d j) ≤ exp (digitCost d w) :=
  (Fourier.le_exp_posLog (w.nonneg _)).trans (exp_le_exp.mpr
    (single_le_sum (f := fun ij : α × α => log⁺ (w (d ij.1 - d ij.2)))
      (fun _ _ => posLog_nonneg) (mem_univ (i,j))))

theorem compatible_height (hx : x ≠ 0) :
    ∃ H : ℝ, ∀ m n (u v : Word α m) (s t : Word α n), 0 < m →
      scaled d x m u v = diff d x n s t →
      logHeight₁ (scaled d x m u v) ≤ H + unitCount x * log m := by
  choose C hC h using fun w : InfinitePlace K =>
    arch d w.1 hx (exp_pos _).le (cost_bound d w.1)
  let bi (w : InfinitePlace K) := log⁺ (C w)
  let bf (v : FinitePlace K) := digitCost d v.1
  have hb : Function.HasFiniteSupport bf :=
    Function.HasFiniteSupport.sum
      (f := fun ij : α × α => fun v : FinitePlace K => log⁺ (v (d ij.1 - d ij.2)))
      (fun _ => Fourier.posLog_support_finite _) univ
  refine ⟨Fourier.psum bi bf,fun m n u v s t hm he => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let B (w : InfinitePlace K) := bi w + if w x = 1 then log m else 0
  have hB (w) : 0 ≤ B w := add_nonneg posLog_nonneg (by split; exact log_nonneg hm'; exact le_rfl)
  have hi (w : InfinitePlace K) : w (scaled d x m u v) ≤ exp (B w) := by
    refine (h w m n u v s t he).trans ?_
    unfold B
    rw [exp_add]
    refine mul_le_mul (Fourier.le_exp_posLog (hC w).le) ?_ ?_ (exp_pos _).le
    · change (if w x = 1 then (m:ℝ) else 1) ≤ _
      split <;> simp [exp_log (by positivity : 0 < (m:ℝ))]
    · split <;> positivity
  have hf (w : FinitePlace K) : w (scaled d x m u v) ≤ exp (bf w) := by
    exact ultrametric d w.1 hx (Fourier.CoreData.finitePlace_nonarch w)
      (exp_pos _).le (cost_bound d _) he
  refine (Fourier.logHeight_le_of_bounds _ hB (fun v => cost_nonneg d v.1) hb hi hf).trans_eq ?_
  unfold Fourier.psum unitCount B
  push_cast
  simp only [mul_add,sum_add_distrib,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  ring

private lemma value_le_exp (x : K) (w : InfinitePlace K) : w x ≤ exp (logHeight₁ x) := by
  refine (Fourier.le_exp_posLog (apply_nonneg w x)).trans (exp_le_exp.mpr ?_)
  rw [Fourier.logHeight₁_eq_psum, Fourier.psum]
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  exact (le_mul_of_one_le_left posLog_nonneg hw).trans
    ((single_le_sum (f := fun v : InfinitePlace K => (v.mult:ℝ) * log⁺ (v x))
      (fun _ _ => mul_nonneg (by positivity) posLog_nonneg) (mem_univ w)).trans
      (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)))

theorem spacing (hx : x ≠ 0) (w : InfinitePlace K) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n (u v : Word α m) (s t : Word α n), 0 < m →
      scaled d x m u v = diff d x n s t → scaled d x m u v ≠ 0 →
      1 ≤ w (scaled d x m u v) * (C * (m:ℝ)^unitCount x) := by
  obtain ⟨H,hH⟩ := compatible_height d x hx
  refine ⟨exp H,exp_pos _,fun m n u v s t hm he hne => ?_⟩
  have h := value_le_exp (scaled d x m u v)⁻¹ w
  rw [logHeight₁_inv,map_inv₀] at h
  rw [mul_comm,← inv_le_iff_one_le_mul₀ (w.pos_iff.mpr hne)]
  apply h.trans
  have hi := exp_le_exp.mpr (hH _ _ _ _ _ _ hm he)
  rwa [exp_add,exp_nat_mul,exp_log (by positivity : 0 < (m:ℝ))] at hi

end
end Astra.Many.Gaps
#print axioms Astra.Many.Gaps.spacing
