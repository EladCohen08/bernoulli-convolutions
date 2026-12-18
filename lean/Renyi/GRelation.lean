import Renyi.GSeries

/-! # An integer overlap gives a monic relation -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {n K : ℕ} {B : ℝ}

def row {R : Type} [Field R] (b : R) (x y : Fin n → Fin K) :=
  ∑ i, (b⁻¹)^i.val * ((x i).val-(y i).val : R)

lemma row_eq (x y : Fin n → Fin K) : row B x y =
    integerVal K B⁻¹ n x - integerVal K B⁻¹ n y := by
  simp only [row,integerVal,seriesVal,mul_sub,sum_sub_distrib]

lemma row_swap (x y : Fin n → Fin K) : row B y x = -row B x y := by
  rw [row_eq,row_eq,neg_sub]

lemma row_head {R : Type} [Field R] (b : R) (x y : Fin (n+1) → Fin K) :
    row b x y = ((x 0).val-(y 0).val : R) +
      b⁻¹ * row b (fun i : Fin n => x i.succ) (fun i => y i.succ) := by
  simp only [row,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',mul_assoc,mul_sum]

lemma tail_bound (hB : 2 < B) (hK : (K:ℝ) ≤ B+1) (x y : Fin n → Fin K) :
    |B⁻¹*row B x y| < 2 := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have hb : 0 < B := by linarith
    rw [row_head,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_lt_iff₀ hb]
    have hx : ((x 0).val:ℝ)+1 ≤ (K : ℝ) := by exact_mod_cast (x 0).isLt
    have hy : ((y 0).val:ℝ)+1 ≤ (K : ℝ) := by exact_mod_cast (y 0).isLt
    have ht := abs_lt.mp (ih (fun i => x i.succ) (fun i => y i.succ))
    exact abs_lt.mpr (by constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) (x 0).val,Nat.cast_nonneg (α := ℝ) (y 0).val])

lemma relation (hB : 2 < B) (hK : (K:ℝ) ≤ B+1) {x y : Fin n → Fin K}
    (hne : x ≠ y) (h : row B x y = 0) :
    ∃ m : ℕ, ∃ u v : Fin m → Fin K, row B u v = B := by
  induction n with
  | zero => exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    let u : Fin n → Fin K := fun i => x i.succ
    let v : Fin n → Fin K := fun i => y i.succ
    rw [row_head] at h
    let t : ℤ := (x 0).val - (y 0).val
    have he : B⁻¹*row B u v = -(t:ℝ) := by
      simp only [t,Int.cast_sub,Int.cast_natCast]
      change ((x 0).val-(y 0).val : ℝ) + B⁻¹*row B u v = 0 at h
      linarith
    have hb : B ≠ 0 := by linarith
    have hr : row B u v = B * -(t:ℝ) := by rw [← he,mul_inv_cancel_left₀ hb]
    have ht := tail_bound hB hK u v
    rw [he,abs_neg] at ht
    have h2 : |t| < 2 := by exact_mod_cast ht
    rw [abs_lt] at h2
    rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with h'|h'|h'
    · exact ⟨n,u,v,by simpa [h'] using hr⟩
    · apply ih (x := u) (y := v) _ (by simpa [h'] using hr)
      intro e
      apply hne
      funext i
      refine Fin.cases ?_ (fun j => congrFun e j) i
      exact Fin.ext (by unfold t at h'; omega)
    · exact ⟨n,v,u,by rw [row_swap,hr,h'];simp⟩

end
end Astra.Resolution
