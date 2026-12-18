import Renyi.VArc
import Renyi.VKernel

/-! # Subexponential absolute Fourier sums on all translated intervals -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

def Translated (β : ℝ) (k : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℝ) (s : Finset ℤ),
    (∀ j ∈ s, |(j:ℝ)-z| ≤ β^n) → ∑ j ∈ s, score β k n j ≤ C * exp (ε*n)

namespace Path
variable {k : ℝ → ℝ} {K b : ℝ}

lemma Suitable.cap (h : Suitable k K) (t : ℝ) : k t ≤ K := by
  have ht := h.lip t (round t)
  have he : k (round t) = 0 := by simpa [h.zero] using h.period 0 (round t)
  rw [he,sub_zero,abs_of_nonneg (h.nonneg _)] at ht
  exact ht.trans (mul_le_of_le_one_right h.knn ((abs_sub_round t).trans (by norm_num)))

lemma Suitable.last (h : Suitable k K) (n : ℕ) (x : ℝ) :
    score (3/2) k n x ≤ exp K * score (3/2) k (n+1) x := by
  rw [score,score,charge,charge,sum_range_succ,← exp_add,exp_le_exp]
  linarith only [h.cap ((3/2:ℝ)⁻¹^n*x)]

theorem Suitable.translated (h : Suitable k K) (hb : 0 ≤ b) (hb' : b < log 2)
    (ht : ∀ z ∈ Set.Icc (0:ℝ) 2, partition k 2 z ≤ exp (2*b)) :
    Translated (3/2) k := by
  intro ε he
  obtain ⟨C,hC,hw⟩ := h.family.uniform (h.sparse hb hb' ht) (by linarith) he
  refine ⟨exp K * 9*C,by positivity,?_⟩
  intro n z s hs
  refine (sum_le_sum fun i (_ : i ∈ s) => h.last n i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((h.arc_sum n z s hs).trans
    (sum_le_card_nsmul _ _ _ fun r _ => hw n (-r))) (exp_pos _).le).trans_eq ?_
  rw [arc_size,nsmul_eq_mul]
  norm_num
  ring

theorem exists_translated : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ Translated (3/2) (fee u) := by
  obtain ⟨u,b,hu,hv,hb,hb',ht⟩ := smooth_gap
  refine ⟨u,hu,hv,(suitable hu hv).translated hb hb' ?_⟩
  intro z hz
  rw [part_two]
  simp_rw [fee_exp hu hv]
  exact ht z hz

end Path

end
end Astra.Dyad
#print axioms Astra.Dyad.Path.exists_translated
