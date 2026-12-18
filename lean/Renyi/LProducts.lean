import Renyi.LUpper

/-! # Product costs and affine changes of a finite grid -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
noncomputable section

variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ] {P R : Law Ω} {Q : Law Γ}

lemma cost_prod (hq : Q.Full) (R P : Law Ω) :
    cost (Q.prod R) (Q.prod P) = cost R P := by
  have he (x : Γ) (y : Ω) :
      log ((Q.prod R).w (x,y) / (Q.prod P).w (x,y)) = log (R.w y / P.w y) := by
    change log (Q.w x * R.w y / (Q.w x * P.w y)) = _
    rw [mul_div_mul_left _ _ (hq x).ne']
  rw [cost,Law.prod_E]
  simp only [he,Law.const,cost]

lemma cost_iid (hr : R.Full) (hp : P.Full) (n : ℕ) :
    cost (R.iid (Fin n)) (P.iid (Fin n)) = n*cost R P := by
  have he (x : Fin n → Ω) :
      log ((R.iid (Fin n)).w x/(P.iid (Fin n)).w x) =
        ∑ i, log (R.w (x i)/P.w (x i)) := by
    rw [Law.iid_w,Law.iid_w,← prod_div_distrib,
      log_prod (fun i _ => (div_pos (hr (x i)) (hp (x i))).ne')]
  unfold cost
  simp only [he,Law.sumE,R.marginal (ι := Fin n) _ (fun y => log (R.w y/P.w y)),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma same_energy (hp : P.Full) (hq : Q.Full) (c : Ω → I) (d : Γ → I) (q : ℝ)
    (he : ∀ g : I → ℝ, P.E (fun x => g (c x)) = Q.E (fun y => g (d y))) :
    en P c q = en Q d q := by
  have hf (j : I) : hist P c j = hist Q d j := he (fun i => flag (i = j))
  have hh := he (fun i => hist P c i ^ (q-1))
  simp only [hist_eq] at hh
  simp only [hf,hist_eq] at hh
  rw [en_full hp,en_full hq,hh]

lemma grid_entropy (hp : P.Full) (X : Ω → ℝ) (z : ℝ) {b : ℝ} (hb : 0 < b) :
    P.H (fun x => ⌊X x⌋) ≤
      P.H (fun x => ⌊z + b*X x⌋) + log (2*(b⁻¹+2)+1) := by
  refine (P.H_split hp _ _).trans (add_le_add le_rfl
    (P.CI_card hp _ _ (by positivity) fun x => ?_))
  apply neighbors (z := ⌊X x⌋) (R := b⁻¹+2) (by positivity)
  intro j hj
  obtain ⟨y,hy,rfl⟩ := in_branch.mp hj
  have h : |X y-X x| ≤ b⁻¹ := by
    have h1 := Int.floor_le (z+b*X y)
    have h2 := Int.lt_floor_add_one (z+b*X y)
    change ⌊z+b*X y⌋ = ⌊z+b*X x⌋ at hy
    rw [hy] at h1 h2
    rw [← mul_le_mul_iff_right₀ hb,mul_inv_cancel₀ hb.ne',← abs_of_pos hb,
      ← abs_mul,mul_sub,abs_le]
    have h3 := Int.floor_le (z+b*X x)
    have h4 := Int.lt_floor_add_one (z+b*X x)
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    Int.floor_le (X x),Int.floor_le (X y),Int.lt_floor_add_one (X x),Int.lt_floor_add_one (X y)]

end
end Astra.Low
