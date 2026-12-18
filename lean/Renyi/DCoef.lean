import Renyi.DPhase

/-! # A digit with two likely outcomes contracts every nonconstant character -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open scoped ComplexConjugate
variable {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ) {L k : ℕ} {g τ : ℝ}

def coef (L k : ℕ) := ∑ x, (P.w x:ℂ) * chi L k (X x)

lemma coef_le (L k : ℕ) : ‖coef P X L k‖ ≤ 1 := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (P.pos _),P.total,le_refl]

lemma coef_square (L k : ℕ) : ‖coef P X L k‖^2 =
    P.E (fun x => P.E (fun y => (chi L k (X x - X y)).re)) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [coef,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum,Law.E,chi_sub]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [show (P.w x:ℂ) * chi L k (X x) * ((P.w y:ℂ) * conj (chi L k (X y))) =
    (P.w x:ℂ) * ((P.w y:ℂ) * (chi L k (X x) * conj (chi L k (X y)))) by ring]
  simp

lemma coef_loss
    (he : ∀ x y : ℤ, low 1 x ≠ low 1 y → (chi L k (x-y)).re ≤ 1 - g) :
    ‖coef P X L k‖^2 ≤
      1 - g * hist P (fun x => low 1 (X x)) 0 * hist P (fun x => low 1 (X x)) 1 := by
  rw [coef_square]
  have hh (x y : Ω) : (chi L k (X x-X y)).re ≤
      1 - g * flag (low 1 (X x) = 0) * flag (low 1 (X y) = 1) := by
    have hu := (Complex.re_le_norm (chi L k (X x-X y))).trans_eq (chi_norm ..)
    by_cases hx : low 1 (X x) = 0
    · by_cases hy : low 1 (X y) = 1
      · rw [flag_true hx,flag_true hy,mul_one,mul_one]
        exact he _ _ (by rw [hx,hy]; decide)
      rw [flag_false hy,mul_zero,sub_zero]; exact hu
    rw [flag_false hx,mul_zero,zero_mul,sub_zero]; exact hu
  refine (P.mono fun x => P.mono (hh x)).trans ?_
  simp only [hist,Law.pr,Law.sub,Law.const,Law.mul,Law.mul',le_refl]

lemma coef_exp (ht : 0 < τ) (hg : 0 < g)
    (he : ∀ x y : ℤ, low 1 x ≠ low 1 y → (chi L k (x-y)).re ≤ 1 - g)
    (j : ℕ) (x : Ω) :
    ‖coef (localLaw P X j x) (fun y => tail j (X y)) L k‖ ≤
      exp (-(g*τ^2/2)*live P X τ j x) := by
  let Q := localLaw P X j x
  by_cases e : τ ≤ hist Q (digitAt X j) 0 ∧ τ ≤ hist Q (digitAt X j) 1
  · rw [live,flag_true e,mul_one]
    apply le_of_sq_le_sq _ (exp_pos _).le
    refine (coef_loss Q (fun y => tail j (X y)) he).trans ?_
    rw [sq,← exp_add,show -(g*τ^2/2)+ -(g*τ^2/2) = -(g*τ^2) by ring]
    refine le_trans ?_ (add_one_le_exp _)
    have ha := mul_le_mul_of_nonneg_left (mul_le_mul e.1 e.2 ht.le (hist_nn ..)) hg.le
    unfold digitAt at ha
    linarith
  rw [live,flag_false e,mul_zero,exp_zero]
  exact coef_le ..

end
end Astra.Dyad
