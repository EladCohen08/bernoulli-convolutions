import Renyi.WOffset

/-! # Bounded images of tails at an expanding place -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

structure Gauge (a : ℝ) where
  f : ℝ → ℝ
  r : ℝ
  gt : 1 < r
  zero : f 0 = 0
  one : f 1 = 1
  nn : ∀ x, 0 ≤ f x
  add : ∀ x y, f (x+y) ≤ f x + f y
  scale : ∀ x, f (a*x) = r * f x

variable {α : Type} [Fintype α] (A : Alphabet α) {a : ℝ}

lemma suffix_bound (ha : 1 < a) (D : Gauge a) :
    ∃ C : ℝ, ∀ n (u v : Word α n), D.f (val A n a⁻¹ u - val A n a⁻¹ v) ≤ C := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun ij : α × α => D.f (A.d ij.1 - A.d ij.2))).bddAbove
  have hM' : 0 ≤ M := (D.nn _).trans (hM ⟨(A.left,A.left),rfl⟩)
  have hr : 1 < D.r := D.gt
  let C := M*D.r/(D.r-1)
  have he : M*D.r + C = D.r*C := by unfold C; field_simp; ring
  have ha0 : 0 < a := by linarith
  refine ⟨C,fun n u v => ?_⟩
  induction n with
  | zero =>
    have hC : 0 ≤ C := div_nonneg (mul_nonneg hM' (by linarith)) (by linarith)
    simpa [Many.val,D.zero] using hC
  | succ n ih =>
    let t := val A n a⁻¹ (fun i => u i.succ) - val A n a⁻¹ (fun i => v i.succ)
    have h (w : Word α (n+1)) :
        val A (n+1) a⁻¹ w = A.d (w 0) + a⁻¹ * val A n a⁻¹ (fun i => w i.succ) := by
      unfold Many.val Many.term
      rw [Fin.sum_univ_succ,mul_sum]
      simp [pow_succ',mul_assoc]
    rw [h,h,add_sub_add_comm,← mul_sub]
    refine (D.add _ _).trans (add_le_add (show D.f (A.d (u 0) - A.d (v 0)) ≤ M from
      hM ⟨(u 0,v 0),rfl⟩) (show D.f (a⁻¹*t) ≤ C-M from ?_) |>.trans (by linarith))
    apply le_of_mul_le_mul_left _ (by linarith : 0 < D.r)
    rw [← D.scale,mul_inv_cancel_left₀ ha0.ne']
    have ht : D.f t ≤ C := ih _ _
    linarith

lemma Gauge.power (D : Gauge a) (n : ℕ) : D.f (a^n) = D.r^n := by
  induction n with
  | zero => simp [D.one]
  | succ n ih => rw [pow_succ',D.scale,ih,pow_succ']

lemma Gauge.unbounded (ha : 1 < a) (D : Gauge a) (M : ℝ) :
    ∃ t, Offset A a t ∧ M < D.f t := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M D.gt
  refine ⟨a^(k+1),offset_power A ha k,?_⟩
  rw [D.power]
  exact hk.trans_le (pow_le_pow_right₀ D.gt.le (Nat.le_succ k))

end
end Astra.Spacing
