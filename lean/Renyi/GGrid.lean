import Renyi.GSeries
import Renyi.GRepeat
import Renyi.ONow

/-! # From separated integer words to a bound on repeated histograms -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω : Type} [Fintype Ω] {K n m : ℕ} {l T b : ℝ}

def Distinct (K : ℕ) (l : ℝ) :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ x y : Fin n → Fin K, x ≠ y →
    exp (-C*n) ≤ |integerVal K l n x-integerVal K l n y|

omit [Fintype Ω] in
lemma transpose_sum (d : Ω → ℝ) (l : ℝ) (m n : ℕ) (x : Fin n → Fin m → Ω) :
    column (seriesVal d l n) m (Function.swap x) = seriesVal (column d m) l n x := by
  simp only [column,seriesVal,Function.swap,mul_sum]
  rw [sum_comm]

lemma transpose_mean (P : Law Ω) (d : Ω → ℝ) (l : ℝ) (m n : ℕ) (f : ℝ → ℝ) :
    ((P.iid (Fin n)).iid (Fin m)).E (fun x => f (column (seriesVal d l n) m x)) =
      ((P.iid (Fin m)).iid (Fin n)).E (fun x => f (seriesVal (column d m) l n x)) := by
  let e : (Fin n → Fin m → Ω) ≃ (Fin m → Fin n → Ω) :=
    ⟨Function.swap, Function.swap,fun _ => rfl,fun _ => rfl⟩
  unfold Law.E
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro x _
  simp only [e,Equiv.coe_fn_mk,Law.iid_w,transpose_sum]
  rw [Finset.prod_comm]

omit [Fintype Ω] in
lemma digit_error (d : Ω → ℝ) (x : Fin m → Ω) (T : ℝ) :
    |T*column d m x-addUp (digit T d) m x| ≤ (m:ℝ) := by
  simp only [column,addUp,digit,Int.cast_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
  intro i _
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (T*d (x i))]

lemma sparse_test (hT : 0 < T) (i z : ℝ)
    (hd : ∀ x y : Fin n → Fin K, x ≠ y →
      2*(m:ℝ) < T*|integerVal K l n x-integerVal K l n y|) :
    ∑ j, flag (|T*(z+integerVal K l n j)-i| ≤ m) ≤ 1 := by
  by_cases h : ∃ j, |T*(z+integerVal K l n j)-i| ≤ m
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _),flag_true hj]
    intro k _ hk
    apply flag_false
    intro he
    have h' := hd k j hk
    rw [← abs_of_pos hT,← abs_mul] at h'
    exact h'.not_ge (abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp he).1,(abs_le.mp he).2]))
  push Not at h
  rw [sum_eq_zero fun j _ => flag_false (not_le_of_gt (h j))]
  exact zero_le_one

theorem column_peak (P : Law Ω) (d : Ω → ℝ)
    (hp : Pack (P.iid (Fin m)) (column d m) K b) (hb : 0 ≤ b) (hT : 0 < T)
    (hd : ∀ x y : Fin n → Fin K, x ≠ y →
      2*(m:ℝ) < T*|integerVal K l n x-integerVal K l n y|) :
    Peak (P.iid (Fin n)) (digit T (seriesVal d l n)) m (b^n) := by
  intro i
  let f (z : ℝ) := flag (|T*z-i| ≤ m)
  rw [hist,Law.pr]
  refine le_trans (Law.mono _ (g := fun x => f (column (seriesVal d l n) m x))
    (fun x => flag_mono (fun he => ?_))) ?_
  · rw [← he]
    exact digit_error ..
  rw [transpose_mean]
  simpa only [mul_one] using hp.tensor hb n l f (fun _ => flag_nonneg _) 1 zero_le_one
    (fun z => sparse_test hT i z hd)

end
end Astra.Resolution
