import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiRecover

/-! # A four-position bound on the largest probability of a sum -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (val Word)
open Density (dig)
variable {n : ℕ}

lemma solutions_bound (k : ℕ) (a : ℝ) : solutions (4*k) a ≤ (4:ℝ)^k := by
  induction k generalizing a with
  | zero =>
    simp [solutions,Many.Word]
    exact (card_filter_le ..).trans_eq (card_singleton _)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,show 4+4*k = 2+(2+4*k) by omega,solutions,
      ← (Fin.appendEquiv (α := Bool) 2 (2+4*k)).sum_comp,Fintype.sum_prod_type]
    simp_rw [← (Fin.appendEquiv (α := Bool) 2 (4*k)).sum_comp,Fintype.sum_prod_type]
    rw [sum_comm]
    refine (sum_le_sum (s := univ) (fun m _ => middle m a (by positivity) ih)).trans ?_
    simp [Many.Word,pow_succ]
    ring_nf
    exact le_rfl

lemma uniform_mass (n : ℕ) (a : ℝ) :
    Renyi.weight fair l n a = solutions n a * (1/2:ℝ)^n := by
  have he (w : Word Bool n) : (Many.letters fair n).wt w = (1/2:ℝ)^n := by
    change (∏ i, fair.p (w i)) = _
    have hm (d : Bool) : fair.p d = 1/2 := by cases d <;> norm_num [fair,Renyi.binary,Density.wt]
    simp [hm]
  simp only [Renyi.weight,Renyi.fiberMass,solutions,sum_mul,ite_mul,he,one_mul,zero_mul]

lemma four_peak (k : ℕ) : topAtom fair l (4*k) ≤ (1/4:ℝ)^k := by
  obtain ⟨x,_,hx⟩ := topAtom_mem fair l (4*k)
  rw [← hx,uniform_mass,pow_mul]
  refine (mul_le_mul_of_nonneg_right (solutions_bound k x) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

lemma high_entropy : log b < hTop fair l := by
  have hl : Tendsto (fun k : ℕ => 4*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by decide : 0 < 4)) tendsto_id
  refine lt_of_lt_of_le (b := log 2/2) ?_ (ge_of_tendsto ((topAtom_limit fair l).comp hl) ?_)
  · have h := log_lt_log (pow_pos b_pos 2) (b_sq.trans_lt goldenRatio_lt_two)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have h := log_le_log (topAtom_pos ..) (four_peak k)
  rw [log_pow,one_div,log_inv,show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at h
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*k)]
  linarith only [h]

end
end Astra.Fibres.TestCase
