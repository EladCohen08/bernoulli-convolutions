import Renyi.SqScales
import Renyi.SqPressure
import Renyi.SqIntegral

/-! # Removing separation of distinct values from the square criterion -/
open Real Finset Filter Polynomial MeasureTheory
open scoped Classical
namespace Astra.Square
open Many (Alphabet law)
open Renyi (HasDensityIn)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β η u : ℝ} {Q n : ℕ}

structure LongPeriod (β : ℝ) (Q : ℕ) : Prop extends Period β Q where
  tiny : angle Q ≤ (1-β⁻¹)*(1/512)

lemma long_period (hb : 1 < β) : ∃ Q, LongPeriod β Q := by
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have hp : 0 < (1-β⁻¹)*(1/512) := by positivity
  obtain ⟨Q,hQ⟩ := exists_nat_gt (2*π/((1-β⁻¹)*(1/512)))
  have h0 : (0:ℝ) < Q := lt_trans (by positivity) hQ
  have ht : angle Q ≤ (1-β⁻¹)*(1/512) :=
    (div_le_iff₀ h0).mpr (by linarith [(div_lt_iff₀ hp).mp hQ])
  exact ⟨Q,⟨by exact_mod_cast h0,by linarith⟩,ht⟩

lemma long_support (hb : 1 < β) (hq : LongPeriod β Q) (n : ℕ)
    (x : Fin n → α × α) : |series β (phase A Q) n x| ≤ 1/512 := by
  have h0 : 0 < β := by linarith
  have he (v) : |64*phase A Q v| ≤ (1-β⁻¹)*(1/8) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
    linarith [hq.tiny,phase_le A hq.pos v]
  have h := series_range hb he n x
  rw [scalar_series,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)] at h
  linarith [show 0 ≤ β⁻¹^n * (1/8) by positivity]

lemma exact_translate (l : ℝ) (n : ℕ) (t : ℝ) :
    (pairLaw A n).pr (fun w => difVal A l n w = t) ≤ collision A l n 0 := by
  let f := Many.val A n l
  have h := (wordLaw A n).tie_le f (fun v => f v + t)
  simp only [Law.tie,add_left_inj] at h
  have hh : (pairLaw A n).pr (fun w => difVal A l n w = t) =
      ((wordLaw A n).prod (wordLaw A n)).pr (fun w => f w.1 = f w.2+t) := by
    simp only [pairLaw,difVal,sub_eq_iff_eq_add',f]
  rw [hh,collision]
  simp only [pairLaw,difVal,abs_nonpos_iff,sub_eq_zero]
  exact h.trans (by unfold f; linarith)

lemma pair_atom (β : ℝ) (hq : 0 < Q) (n : ℕ) (z : ℝ) :
    ((twin A).iid (Fin n)).pr (fun x => series β (phase A Q) n x = z) ≤
      exp (-(Renyi.h A β⁻¹ 2*n)) := by
  rw [zip_pr A β Q n (fun t => t = z)]
  refine le_trans ?_ ((exact_translate A β⁻¹ n (z/angle Q)).trans (exact_rate A _ n))
  exact Law.mono _ fun x => flag_mono fun e => (eq_div_iff (angle_pos hq).ne').mpr
    ((mul_comm _ _).trans e)

lemma thin_full (hu : 0 < u) (hu1 : u < 1) : (thin A hu hu1.le).Full := by
  intro x
  exact add_pos_of_pos_of_nonneg (mul_pos hu (mul_pos (A.pos _) (A.pos _)))
    (by split; linarith; exact le_rfl)

def differences (x : α × α) := A.d x.1 - A.d x.2

theorem block_input (hb : 1 < β) (hq : LongPeriod β Q)
    (hs : BoundedScales β (differences A)) (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ BlockBound β (penalty A Q u) (Renyi.h A β⁻¹ 2-η) := by
  obtain ⟨K,hK,hj⟩ := hs.delays (angle_pos hq.pos)
  obtain ⟨u,hu,hu1,ht⟩ := thin_choice A (show 0 < 2*η by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  refine ⟨u,hu,hu1,K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨J,hJ,hD⟩ := hj n hn
  let P := thin A hu hu1.le
  refine ⟨_,_,P.iid (Fin n),series β (phase A Q) n,J,
    P.iid_full (thin_full A hu hu1), (thin_sym A Q hu hu1.le).series β n,
    penalty_realized A hb hq.toPeriod hu hu1 n,long_support A hb hq n,hJ,hD,?_⟩
  intro x
  have hh (y : Fin n → α × α) : (P.iid (Fin n)).w y ≤
      exp (n*η) * ((twin A).iid (Fin n)).w y := by
    rw [Law.iid_w,Law.iid_w,exp_nat_mul]
    refine (Finset.prod_le_prod₀ (s := univ) (fun i _ => P.pos (y i))
      (fun i _ => ht (y i))).trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Law.cell_eq]
  let z := series β (phase A Q) n x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pair_atom A β hq.pos n z)
    (exp_pos (n*η)).le).trans_eq (by rw [← exp_add]; congr 1; ring))
  unfold Law.pr Law.E
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh y) (flag_nonneg _)

lemma difference_scales (hb : 1 < β) (ha : IsAlgebraic ℚ β) :
    BoundedScales β (differences A) := by
  let _ : Nonempty α := ⟨A.left⟩
  exact algebraic_scales _ hb ha

end
end Astra.Square
#print axioms Astra.Square.block_input
