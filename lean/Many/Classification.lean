import Many.Projection
import Many.Endpoint
import Many.Height

/-! # Finite random sums with exact overlaps
Strict necessity does not require algebraic interior digits. -/
open Real MeasureTheory Finset
namespace Astra.Many
open Overlap (Offset)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {a : ℝ}

private lemma words {z : ℂ} {t : ℝ} {v : ℂ} (h : Offset a z t v) (ha : 0 < a) :
    ∃ m : ℕ, ∃ u b : Word α m, val A m a⁻¹ u - val A m a⁻¹ b = (a⁻¹)^m*t := by
  induction h with
  | zero => exact ⟨0,fun _ => A.left,fun _ => A.left,by simp⟩
  | @step x w h i j hi hj ih =>
    obtain ⟨m,u,b,he⟩ := ih
    have digit (d : ℝ) (hd : d = 0 ∨ d = 1) : ∃ f, val A 1 a⁻¹ f = d := by
      rcases hd with rfl|rfl
      · exact ⟨fun _ => A.left,by simp [val,term,A.zero]⟩
      · exact ⟨fun _ => A.right,by simp [val,term,A.one]⟩
    obtain ⟨f,hf⟩ := digit i hi
    obtain ⟨g,hg⟩ := digit j hj
    refine ⟨m+1,Fin.append u f,Fin.append b g,?_⟩
    rw [append_value,append_value,hf,hg,pow_succ,sub_eq_iff_eq_add.mp he]
    field_simp
    ring

private lemma suffix_bound (ha : 1 < a) (D : Detector a) :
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
    simpa [val,D.zero] using hC
  | succ n ih =>
    let t := val A n a⁻¹ (fun i => u i.succ) - val A n a⁻¹ (fun i => v i.succ)
    have h (w : Word α (n+1)) :
        val A (n+1) a⁻¹ w = A.d (w 0) + a⁻¹ * val A n a⁻¹ (fun i => w i.succ) := by
      unfold val term
      rw [Fin.sum_univ_succ,mul_sum]
      simp [pow_succ',mul_assoc]
    rw [h,h,add_sub_add_comm,← mul_sub]
    refine (D.add _ _).trans (add_le_add (show D.f (A.d (u 0) - A.d (v 0)) ≤ M from
      hM ⟨(u 0,v 0),rfl⟩) (show D.f (a⁻¹*t) ≤ C-M from ?_) |>.trans (by linarith))
    apply le_of_mul_le_mul_left _ (by linarith : 0 < D.r)
    rw [← D.scale,mul_inv_cancel_left₀ ha0.ne']
    have ht : D.f t ≤ C := ih _ _
    linarith

theorem persistent (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) : Persistent A a⁻¹ := by
  obtain ⟨D⟩ := detector ha ha' halg hi hs
  obtain ⟨C,hC⟩ := suffix_bound A ha D
  obtain ⟨t,z,w,ho,ht,hv⟩ := D.large C
  have ha0 : 0 < a := by linarith
  obtain ⟨m,u,v,he⟩ := words A ho ha0
  have hall (n : ℕ) (x y : Word α n) :
      val A m a⁻¹ u + (a⁻¹)^m * val A n a⁻¹ x ≠ val A m a⁻¹ v + (a⁻¹)^m * val A n a⁻¹ y := by
    intro h
    have heq : t = val A n a⁻¹ y - val A n a⁻¹ x := by
      apply mul_left_cancel₀ (by positivity : (a⁻¹)^m ≠ 0)
      linarith
    exact hv.not_ge (heq.symm ▸ hC n y x)
  refine ⟨m,?_,u,v,?_,hall⟩
  · by_contra! hn
    have e : m = 0 := by omega
    subst m
    exact hall 0 u v (by simp [val])
  · rw [he,abs_mul,abs_of_pos (by positivity : 0 < (a⁻¹)^m)]
    exact mul_lt_mul_of_pos_left ht (by positivity)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem strict (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) (hac : law A a⁻¹ ≪ volume) :
    log a < rate A a⁻¹ := by
  have hl : 1/2 < a⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) (by linarith : 0 < a)]
    exact ha'
  simpa only [inv_inv] using strict_of_persistent A hl (inv_lt_one_of_one_lt₀ ha)
    hac (persistent A ha ha' halg hi hs)

theorem criterion (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) (hd : ∀ i, IsAlgebraic ℚ (A.d i)) :
    law A a⁻¹ ≪ volume ↔ log a < rate A a⁻¹ :=
  ⟨strict A ha ha' halg hi hs,algebraic_ac A ha ha' halg hi hs hd⟩

end
end Astra.Many
#print axioms Astra.Many.strict
#print axioms Astra.Many.criterion
