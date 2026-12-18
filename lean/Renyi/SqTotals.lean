import Renyi.SqMartingale

/-! # Summing the predictable discounts over times and copies -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {B b t : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

namespace Law
variable (P : Law Ω)

lemma iid_product (f : ι → Ω → ℝ) :
    (P.iid ι).E (fun x => ∏ i, f i (x i)) = ∏ i, P.E (f i) := by
  unfold E
  simp_rw [iid_w,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Ω) (fun i b => P.w b * f i b)).symm

lemma iid_exp_le {f : Ω → ℝ} {u C : ℝ} (h : P.E (fun y => exp (u * f y)) ≤ exp C) :
    (P.iid ι).E (fun x => exp (u * ∑ i, f (x i))) ≤ exp (C*(Fintype.card ι)) := by
  simp_rw [mul_sum,Real.exp_sum]
  rw [P.iid_product (fun _ : ι => fun y => exp (u * f y)),prod_const,card_univ,
    mul_comm C,exp_nat_mul]
  exact pow_le_pow_left₀ (Law.nonneg _ fun _ => (exp_pos _).le) h _

lemma watch_bound (hp : P.Full) (hB : 1 ≤ B) (hb : 1 ≤ b) (h : Tiles B Y c)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 2*B ≤ t) (z : ℝ) (n : ℕ) :
    (P.iid ι).E (fun x => exp (-(2*log B * ((∑ i, defect P B b Y c n (x i))/t^2))) *
        P.watch B t z Y c n x) ≤ exp (lossRate B b * n) := by
  let g := fun j (x : ι → Ω) => -(2*log B * P.shortfall B b t Y c j x)
  have he (j : ℕ) : Reads (observe ι c j) (g j) := by
    intro x y e
    unfold g shortfall
    rw [sum_congr rfl (fun i _ => P.poor_reads (B := B) (b := b) (Y := Y)
      j (x i) (y i) (congrFun e i))]
  have hn (j : ℕ) : Reads (observe ι c (j+1)) (observe ι c j) :=
    fun x y e => funext fun i => h.nest j _ _ (congrFun e i)
  have hp' := P.iid_full (ι := ι) hp
  have hs (j : ℕ) (x : ι → Ω) :
      ((P.iid ι).given (observe ι c j) x).E (fun y => exp (g j y)*P.watch B t z Y c (j+1) y) ≤
        exp (lossRate B b)*P.watch B t z Y c j x := by
    rw [Law.given_mul _ hp' x (show Reads (observe ι c j) (fun y => exp (g j y))
      from fun _ _ e => congrArg exp (he j _ _ e))]
    exact P.watch_step hp hB hb h hm ht z j x
  have hv (x : ι → Ω) :
      -(2*log B * ((∑ i, defect P B b Y c n (x i))/t^2)) = ∑ j ∈ range n, g j x := by
    unfold g defect shortfall
    rw [sum_neg_distrib,← mul_sum,← sum_div,sum_comm]
  simp_rw [hv]
  refine ((P.iid ι).process hp' hn (fun j => (hn j).trans (he j)) hs n).trans ?_
  exact mul_le_of_le_one_right (exp_pos _).le (Law.le _ fun _ => pot_le one_pos _)

lemma watch_split (hp : P.Full) (hB : 1 ≤ B) (hb : 1 ≤ b) (h : Tiles B Y c)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 2*B ≤ t) (z : ℝ) (n : ℕ)
    {u C : ℝ} (hu : 0 ≤ u)
    (hC : P.E (fun y => exp (u * defect P B b Y c n y)) ≤ exp C) (T : ℝ) :
    (P.iid ι).E (P.watch B t z Y c n) ≤
      exp (2*log B*T + lossRate B b*n) + exp ((C-u*T)*t^2) := by
  let d := defect P B b Y c n
  let W := P.watch B t z Y c n (ι := ι)
  let A := fun x : ι → Ω => ∑ i, d (x i)
  have ht' : 0 < t := by linarith
  have h2 := P.iid_exp_le (ι := ι) hC
  rw [hm] at h2
  rw [exp_add,sub_mul,exp_sub,div_eq_inv_mul]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (P.watch_bound hp hB hb h hm ht z n) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [← Law.mul,← Law.mul,← Law.add]
  apply Law.mono
  intro x
  change W x ≤ exp (2 * log B * T) * (exp (-(2*log B*(A x / t^2))) * W x) +
    (exp (u*T*t^2))⁻¹ * exp (u*A x)
  have hpw : 0 < W x := pot_pos one_pos _
  rw [← mul_assoc,← exp_add,← exp_neg,← exp_add]
  rcases le_total (A x / t^2) T with hh|hh
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hpw.le
      (one_le_exp (by nlinarith [log_nonneg hB]))) (exp_pos _).le
  have hh' := (le_div_iff₀ (by positivity)).mp hh
  exact le_add_of_nonneg_of_le (by positivity)
    ((pot_le one_pos _).trans (one_le_exp (by nlinarith)))

end Law
end
end Astra.Square
