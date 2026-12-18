import Renyi.GRelation
import Renyi.CPowers

/-! # Transfer of an integer relation to the expanding conjugates -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Polynomial
variable {n K L : ℕ} {a : ℝ}

def backwards (x y : Fin n → Fin K) : ℤ[X] :=
  ∑ i, C ((x i).val-(y i).val : ℤ) * X^(n-i.val)

def testPoly (x y : Fin n → Fin K) : ℤ[X] := X^(n+1)-backwards x y

lemma test_monic (x y : Fin n → Fin K) : (testPoly x y).Monic := by
  have hd : (backwards x y).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.sub_le ..
  apply monic_X_pow_sub
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hd.trans_lt (Nat.lt_succ_self _)))

lemma test_root {R : Type} [Field R] [Algebra ℤ R] {b : R} (hb : b ≠ 0)
    (x y : Fin n → Fin K) :
    aeval b (testPoly x y) = 0 ↔ row b x y = b := by
  have e : aeval b (backwards x y) = b^n * row b x y := by
    simp only [backwards,map_sum,map_mul,map_pow,aeval_X,
      map_sub,map_natCast,row,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_sub₀ _ hb i.isLt.le,inv_pow]
    ring
  rw [testPoly,map_sub,map_pow,aeval_X,e,pow_succ,sub_eq_zero,
    mul_right_inj' (pow_ne_zero n hb),eq_comm]

theorem transfer (ha : 1 < a) (hL : 0 < L)
    {x y : Fin n → Fin K} (h : row (a^L) x y = a^L) :
    IsIntegral ℤ a ∧ ∀ z : ℂ, aeval z (minpoly ℤ a) = 0 → 1 < ‖z‖ →
      row (z^L) x y = z^L := by
  have he := (test_root (pow_ne_zero L (zero_lt_one.trans ha).ne') x y).mpr h
  have hi : IsIntegral ℤ a := IsIntegral.of_pow hL ⟨_,test_monic x y,he⟩
  refine ⟨hi,fun z hz hlt => ?_⟩
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hlt)
  rw [← test_root (pow_ne_zero L hn)]
  have hh := (Overlap.evaluation_iff hi hz ((testPoly x y).comp (X^L))).mp
    (by simp [aeval_comp,he])
  simpa [aeval_comp] using hh

end
end Astra.Resolution
