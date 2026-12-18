import Renyi.WScore

/-! # Decay along the rescaled orbit of every exterior frequency -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open Polynomial
variable {α : Type} [Fintype α] {β x δ : ℝ} {Q : ℕ} {F : ℤ[X]}

lemma high_charge {k : ℝ → ℝ} (h : Diverges β k) (hb : 1 < β) (hx : 1 ≤ |x|) (R : ℝ) :
    ∃ m : ℕ, R < charge β k m (β^m*x) := by
  have h0 := zero_lt_one.trans hb
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx hb
  let y := x/β^(j+1)
  have hy : 1 ≤ β*|y| := by
    unfold y
    rw [abs_div,abs_of_pos (by positivity : 0 < β^(j+1)),pow_succ,← mul_div_assoc,
      one_le_div (by positivity),mul_comm _ β]
    exact mul_le_mul_of_nonneg_left hj h0.le
  have hy' : |y| ≤ 1 := by
    rw [show y = x/β^(j+1) from rfl,abs_div,abs_of_pos (by positivity : 0 < β^(j+1)),
      div_le_one (by positivity)]
    exact hj'.le
  let D := ∑ i ∈ range (j+1+1), k (β^i*y)
  obtain ⟨n,hn,hu,hj''⟩ := ((h 1 one_pos).and
    (((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (R+D))).and (eventually_ge_atTop (j+1)))).exists
  let m := n-(j+1)
  refine ⟨m,?_⟩
  have he : R+D < ∑ i ∈ range (n+1), k (β^i*y) := by
    exact (show R+D < log n from hu).trans_le
      (by simpa only [one_mul] using hn y hy hy')
  rw [show n+1 = (j+1+1)+m by unfold m;omega,sum_range_add] at he
  rw [charge_steps h0]
  have hv (i : ℕ) : β^(j+1+1+i)*y = β^(i+1)*x := by
    rw [show j+1+1+i = j+1+(i+1) by omega,pow_add]
    unfold y; field_simp
  simp_rw [hv] at he
  unfold D at he
  linarith

theorem little (A : Alphabet α) (hβ : Fourier.AlgBase β F) (hq : 0 < Q)
    (hx : 1 ≤ |x|) (hδ : 0 < δ) :
    ∃ m : ℕ, spec A β Q m (β^m*x) < δ := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hu : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,hc⟩ := penalty_controls A hq hp hu
  have hh := (algebraic_forced hβ hc).diverges (penalty_even A Q _)
  obtain ⟨m,hm⟩ := high_charge hh hβ.one_lt hx (-log δ)
  refine ⟨m,lt_of_le_of_lt ?_ (show score β (penalty A Q (1/2)) m (β^m*x) < δ from ?_)⟩
  · rw [spec,score_prod A Q hp hu]
    exact Finset.prod_le_prod₀ (fun i _ => pure_nonneg ..) (fun i _ => mixed_dominates A Q hu.le _)
  rw [score,← lt_log_iff_exp_lt hδ]
  linarith

end
end Astra.Spacing
