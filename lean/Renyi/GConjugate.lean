import Renyi.GRelation

/-! # A second large root cannot occur -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {n K : ℕ} {B : ℝ} {w : ℂ}

/-- The coefficient bound controls the divided difference uniformly in the word length. -/
lemma two_roots (hB : 2 < B) (hK : (K:ℝ) ≤ B+1) (hw : 4 ≤ ‖w‖)
    (x y : Fin n → Fin K) :
    ‖row w x y - (Complex.ofReal (row B x y))‖ ≤ 3/4*‖w-(B:ℂ)‖ := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    let u : Fin n → Fin K := fun i => x i.succ
    let v : Fin n → Fin K := fun i => y i.succ
    have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hp : B ≠ 0 := by linarith
    have he : w * (row w x y - (Complex.ofReal (row B x y))) =
        (row w u v - (Complex.ofReal (row B u v))) - (w-(B:ℂ)) * ((B⁻¹*row B u v:ℝ) : ℂ) := by
      rw [row_head,row_head B]
      simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,
        Complex.ofReal_mul,Complex.ofReal_inv, u, v]
      have hp' := Complex.ofReal_ne_zero.mpr hp
      field_simp
      ring
    have ht := norm_sub_le (row w u v - (Complex.ofReal (row B u v)))
      ((w-(B:ℂ)) * ((B⁻¹*row B u v:ℝ) : ℂ))
    rw [← he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at ht
    have hu := mul_le_mul_of_nonneg_left (tail_bound hB hK u v).le (norm_nonneg (w-(B:ℂ)))
    linarith only [ht,hu,ih u v,norm_nonneg (w-(B:ℂ)),
      mul_le_mul_of_nonneg_right hw (norm_nonneg (row w x y - (Complex.ofReal (row B x y))))]

lemma impossible (hB : 2 < B) (hK : (K:ℝ) ≤ B+1) (hw : 4 ≤ ‖w‖)
    (hne : w ≠ (B:ℂ)) {x y : Fin n → Fin K} (h : row B x y = B) (h' : row w x y = w) :
    False := by
  have ht := two_roots hB hK hw x y
  rw [h,h'] at ht
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]

end
end Astra.Resolution
