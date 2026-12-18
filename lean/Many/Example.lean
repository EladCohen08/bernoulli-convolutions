import Many.Residue

/-! # Three distinct digits, exact collisions and a density -/
open Finset Real MeasureTheory Polynomial
open scoped Classical
namespace Astra.Many.Three
noncomputable section

variable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p + q < 1)

/-- The last letter has mass q. The remaining mass is split arbitrarily. -/
def system : Alphabet (Fin 3) where
  p := ![p,1-p-q,q]
  pos := by intro i; fin_cases i <;> simp <;> linarith
  total := by simp [Fin.sum_univ_succ]
  d := ![0,2/3,1]
  lo := by intro i; fin_cases i <;> norm_num
  hi := by intro i; fin_cases i <;> norm_num
  left := 0
  right := 2
  zero := rfl
  one := rfl

theorem collision :
    (![1,0] : Word (Fin 3) 2) ≠ ![0,2] ∧
      val (system hp hq hs) 2 (2/3) ![1,0] = val (system hp hq hs) 2 (2/3) ![0,2] := by
  constructor
  · intro he
    have := congrFun he 0
    norm_num at this
  · norm_num [val,term,system,Fin.sum_univ_succ]

theorem lower :
    (1-q) * -log (1-q) + q * -log q ≤ rate (system hp hq hs) (2/3) := by
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have h := residue_lower (system hp hq hs) ![0,2,3] (C := 3) (by norm_num) hc
    (by norm_num) (by intro i; fin_cases i <;> norm_num [system])
  norm_num [Overlap.observed,Information.mass,Fin.sum_univ_succ,system] at h
  rw [show p + (1 - p - q) = 1-q by ring] at h
  unfold system
  linarith only [h]

private lemma not_integral : ¬ IsIntegral ℤ ((3/2:ℝ):ℂ) := by
  intro h
  obtain ⟨m,hm⟩ := Fourier.int_of_rat_integral (q := 3/2) (by norm_num at *; exact h)
  have he : 2*m = 3 := by exact_mod_cast (show 2*(m:ℚ) = 3 by rw [hm]; norm_num)
  omega

theorem ac (h : log (3/2) < (1-q) * -log (1-q) + q * -log q) :
    law (system hp hq hs) (2/3) ≪ volume := by
  have halg : IsAlgebraic ℚ (3/2:ℝ) := by
    simpa using (isAlgebraic_algebraMap (A := ℝ) (3/2:ℚ))
  have hn : ¬ IsPisot (3/2) := by
    rintro ⟨_,P,_,hz,hm,_⟩
    exact not_integral ⟨P,hm,(mem_aroots.mp hz).2⟩
  have ht : ¬ IsSalem (3/2) := by
    rintro ⟨_,P,_,hz,hm,_⟩
    exact not_integral ⟨P,hm,(mem_aroots.mp hz).2⟩
  rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num]
  apply algebraic_ac _ (by norm_num) (by norm_num) halg hn ht
  · intro i
    fin_cases i
    · exact isAlgebraic_zero
    · simpa [system] using (isAlgebraic_algebraMap (A := ℝ) (2/3:ℚ))
    · exact isAlgebraic_one
  · rw [show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
    exact h.trans_le (lower hp hq hs)

theorem half (h : p + 1/2 < 1) :
    law (system hp (show (0:ℝ) < 1/2 by norm_num) h) (2/3) ≪ volume := by
  apply ac
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,one_div,log_inv]
  linarith [log_lt_log (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3:ℝ)/2 < 2)]

end
end Astra.Many.Three
#print axioms Astra.Many.Three.collision
#print axioms Astra.Many.Three.half
