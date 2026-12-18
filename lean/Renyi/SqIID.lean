import Renyi.SqSmooth

/-! # Fourier product formula for a finite random series -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {P : Law Ω} {X : Ω → ℝ}

lemma Sym.sine (hs : Sym P X) (a : ℝ) : P.E (fun i => sin (a * X i)) = 0 := by
  have h := hs (fun y => sin (a*y))
  simp only [mul_neg,sin_neg,Law.E,mul_neg,sum_neg_distrib] at h
  unfold Law.E
  linarith

lemma trig_product (hs : Sym P X) (a : ι → ℝ) (s : Finset ι) :
    (P.iid ι).E (fun x => cos (∑ i ∈ s, a i * X (x i))) = ∏ i ∈ s, P.trig X (a i) ∧
    (P.iid ι).E (fun x => sin (∑ i ∈ s, a i * X (x i))) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g := fun x : ι → Ω => ∑ j ∈ s, a j * X (x j)
    have he (x : ι → Ω) (y : Ω) :
        ∑ j ∈ insert i s, a j * X (update x i y j) = g x + a i * X y := by
      rw [sum_insert hi,update_self,add_comm]
      exact congrArg (· + a i * X y) (sum_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])
    constructor
    · rw [← P.resample i,prod_insert hi]
      simp only [he,cos_add,P.sub,P.mul,hs.sine,mul_zero,sub_zero,Law.mul']
      unfold g
      rw [ih.1,mul_comm]
      rfl
    rw [← P.resample i]
    simp only [he,sin_add,P.add,P.mul,hs.sine,mul_zero,add_zero,Law.mul']
    unfold g
    rw [ih.2,zero_mul]

def series (β : ℝ) (X : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) := ∑ i, β⁻¹^i.val * X (x i)

lemma series_cos (hs : Sym P X) (β : ℝ) (n : ℕ) (t : ℝ) :
    (P.iid (Fin n)).trig (series β X n) t =
    ∏ i ∈ range n, P.trig X (β⁻¹^i*t) := by
  rw [Law.trig,← Fin.prod_univ_eq_prod_range (fun i => P.trig X (β⁻¹^i*t))]
  simpa only [series,mul_sum,← mul_assoc,mul_comm t (β⁻¹^_)]
    using (trig_product hs (fun i : Fin n => β⁻¹^i.val*t) univ).1

lemma series_sin (hs : Sym P X) (β : ℝ) (n : ℕ) (t : ℝ) :
    (P.iid (Fin n)).E (fun x => sin (t * series β X n x)) = 0 := by
  simpa only [series,mul_sum,← mul_assoc,mul_comm t (β⁻¹^_)]
    using (trig_product hs (fun i : Fin n => β⁻¹^i.val*t) univ).2

omit [Fintype Ω] in
lemma series_range {β : ℝ} (hb : 1 < β) (h : ∀ x, |X x| ≤ (1-β⁻¹)*(1/8))
    (n : ℕ) (x : Fin n → Ω) : |series β X n x| + β⁻¹^n*(1/8) ≤ 1/8 := by
  have h0 : 0 < β := by linarith
  have hh (i : Fin n) : |β⁻¹^i.val*X (x i)| ≤ β⁻¹^i.val * ((1-β⁻¹)*(1/8)) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^i.val)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  refine (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => hh i)))
    le_rfl).trans ?_
  rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => β⁻¹^i),
    geom_sum_eq (inv_lt_one_of_one_lt₀ hb).ne]
  have h1 := (inv_lt_one_of_one_lt₀ hb).ne
  rw [← mul_assoc,show 1-β⁻¹ = -(β⁻¹-1) by ring,mul_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  linarith

end
end Astra.Square
