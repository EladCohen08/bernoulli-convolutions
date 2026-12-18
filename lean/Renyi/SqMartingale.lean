import Renyi.SqPoor

/-! # A predictable discount for the concentration potential of a sum -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {B b t : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

def observe (ι : Type) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) := fun i => c j (x i)
def lossRate (B b : ℝ) := log 82240 + 4 * log b - log B

lemma discount_cost (hB : 1 ≤ B) (hb : 1 ≤ b) {V u W A : ℝ}
    (hu : 0 ≤ u) (hv : (1-u)/b^4 ≤ V) (hw : 0 ≤ W) (ha : 0 ≤ A)
    (h1 : V * W ≤ 41120 * B⁻¹ * A) (h2 : W ≤ 10*A) :
    exp (-(2*log B*u)) * W ≤ exp (lossRate B b) * A := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have he : exp (lossRate B b) = 82240*b^4 / B := by
    rw [lossRate,exp_sub,exp_add,exp_log (by norm_num : (0:ℝ)<82240),exp_log hB',
      show 4 * log b = log (b^4) by rw [log_pow]; norm_num,exp_log (by positivity)]
  rw [he]
  rcases le_total u (1/2) with h|h
  · have h3 := (div_le_iff₀ (by positivity : 0 < b^4)).mp hv
    refine (mul_le_of_le_one_left hw (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (log_nonneg hB)) hu)))).trans ?_
    rw [div_mul_eq_mul_div,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right h3 hw,
      mul_le_mul_of_nonneg_right h hw,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ b^4)]
  have he1 : exp (-(2*log B*u)) ≤ B⁻¹ := by
    rw [← (show exp (-log B) = B⁻¹ by rw [exp_neg,exp_log hB'])]
    exact exp_le_exp.mpr (by nlinarith [log_nonneg hB])
  refine (mul_le_mul he1 h2 hw (by positivity)).trans ?_
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 4))
    (by positivity : 0 ≤ B⁻¹*A),mul_nonneg (inv_nonneg.mpr hB'.le) ha]

namespace Law
variable (P : Law Ω)

def shortfall (B b t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) :=
  (∑ i, P.poor B b Y c j (x i))/t^2

def off (B t z : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) :=
  ((∑ i, P.forecast B Y c j (x i)) - B^j * z) / t

def watch (B t z : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) :=
  pot 1 (P.off B t z Y c j x)

omit [DecidableEq ι] in
lemma off_step (hB : 0 < B) (z t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ)
    (j : ℕ) (x : ι → Ω) :
    P.watch B t z Y c (j+1) x =
      pot B⁻¹ (P.off B t z Y c j x + ∑ i, P.move B Y c j (x i) / t) := by
  rw [watch,← pot_rescale (inv_pos.mpr hB)]
  congr 1
  unfold off move
  rw [← sum_div,sum_sub_distrib,← sum_div,pow_succ]
  field_simp
  ring

omit [DecidableEq ι] in
lemma move_variance (hp : P.Full) (hB : 0 < B) (h : Tiles B Y c)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 0 < t) (b : ℝ) (j : ℕ) (x : ι → Ω) :
    let V := sumVar (fun i => P.given (c j) (x i)) (fun _ y => P.move B Y c j y / t)
    (1 - P.shortfall B b t Y c j x)/b^4 ≤ V ∧ V ≤ 4 := by
  intro V
  have he : V = (∑ i, P.vari B Y c j (x i)) / t^2 := by
    simp only [V,sumVar,vari,div_pow,div,← sum_div]
  rw [he,shortfall]
  have h1 := sum_le_sum (s := univ) fun i _ => P.vari_min b B Y c j (x i)
  have h2 := sum_le_sum (s := univ) fun i _ => P.vari_max hp hB h j (x i)
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hm,mul_one] at h1
  rw [sum_const,card_univ,nsmul_eq_mul,hm] at h2
  constructor
  · rw [one_sub_div (by positivity),div_right_comm]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma watch_step (hp : P.Full) (hB : 1 ≤ B) (hb : 1 ≤ b) (h : Tiles B Y c)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 2*B ≤ t) (z : ℝ) (j : ℕ) (x : ι → Ω) :
    exp (-(2*log B * P.shortfall B b t Y c j x)) *
        ((P.iid ι).given (observe ι c j) x).E (P.watch B t z Y c (j+1)) ≤
      exp (lossRate B b)*P.watch B t z Y c j x := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have ht' : 0 < t := by linarith
  let Q := fun i => P.given (c j) (x i)
  let F := fun (_ : ι) y => P.move B Y c j y / t
  let a := P.off B t z Y c j x
  have hF (i : ι) : (Q i).E (F i) = 0 := by
    unfold F Q
    rw [div,P.move_center hp hB' h,zero_div]
  have hu (i : ι) (y : Ω) : |F i y| ≤ B⁻¹ := by
    unfold F
    rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',inv_mul_eq_div,
      le_div_iff₀ hB']
    exact (mul_le_mul_of_nonneg_right (P.move_bound hp hB' h j y) hB'.le).trans ht
  have he : ((P.iid ι).given (observe ι c j) x).E (P.watch B t z Y c (j+1)) =
      (bundle Q).E (fun y => pot B⁻¹ (a + acc F y)) := by
    refine Eq.trans ?_ (congrArg (fun R : Law (ι → Ω) =>
      R.E (fun y => pot B⁻¹ (a + acc F y))) (P.iid_given hp (c j) x))
    apply Law.given_cong _ (P.iid_full hp)
    intro y hy
    rw [P.off_step hB']
    have h1 : P.off B t z Y c j y = a := by
      unfold a off
      rw [sum_congr rfl (fun i _ => P.forecast_reads (B := B) (Y := Y)
        j (y i) (x i) (congrFun hy i))]
    rw [h1]; rfl
  rw [he]
  obtain ⟨hlo,hhi⟩ := P.move_variance hp hB' h hm ht' b j x
  have hm' : 0 ≤ P.shortfall B b t Y c j x :=
    div_nonneg (sum_nonneg fun _ _ => flag_nonneg _) (sq_nonneg _)
  exact discount_cost hB hb hm' hlo (Law.nonneg _ fun _ => (pot_pos (inv_pos.mpr hB') _).le)
    (pot_pos one_pos _).le
    (potential_step Q hF (inv_pos.mpr hB') (inv_le_one_of_one_le₀ hB) hu hhi a)
    (potential_crude Q hF (inv_pos.mpr hB') (inv_le_one_of_one_le₀ hB) hhi a)

end Law
end
end Astra.Square
