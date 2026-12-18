import Renyi.MCover

/-! # A variable-length cover costs its exponential rate plus the exceptional positions -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section

lemma summable_decrease {c : ℝ} (hc : c < 0) :
    Summable (fun n : ℕ => exp (c*n)) := by
  simpa only [mul_comm c,exp_nat_mul] using
    (summable_geometric_of_lt_one (exp_pos c).le (exp_lt_one_iff.mpr hc))

lemma choose_length {b a : ℝ} (hab : b < a) :
    ∃ L : ℕ, 0 < L ∧ ∀ M, (∑ m ∈ Icc L M, exp ((b-a)*m)) ≤ 1/2 := by
  let f := fun m : ℕ => exp ((b-a)*m)
  have hs : Summable f := summable_decrease (sub_neg.mpr hab)
  obtain ⟨L,hL,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_sum_nat_add f).eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨L,hL,fun M => ?_⟩
  have hh := (summable_nat_add_iff L).mpr hs
  have hi : Set.InjOn (fun m : ℕ => m-L) (↑(Icc L M)) := by
    intro i hi j hj he
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    dsimp at he
    omega
  refine le_trans ?_ ((hh.sum_le_tsum ((Icc L M).image fun m => m-L)
    (fun i _ => (exp_pos _).le)).trans h.le)
  rw [sum_image hi]
  exact sum_congr rfl (fun m hm => by rw [Nat.sub_add_cancel (mem_Icc.mp hm).1]) |>.le

namespace Code
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    (P : Measure Ω) [IsProbabilityMeasure P] {b a : ℝ} {L : ℕ}

def penalty := C.size + log 2

lemma penalty_pos : 0 < C.penalty :=
  add_pos_of_nonneg_of_pos C.size_nn (log_pos (by norm_num))

lemma count_paths (ha : 0 ≤ a) (hL : 0 < L)
    (hs : ∀ M, (∑ m ∈ Icc L M, exp ((b-a)*m)) ≤ 1/2)
    (M : ℕ) (hM : L ≤ M) (n : ℕ) (r : ℝ) :
    ((C.paths (C.bad P b L M) n r).card:ℝ) ≤
      exp (C.size*M+a*n+C.penalty*r) := by
  let B := C.bad P b L M
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rcases le_or_gt n M with hn|hn
    · exact C.short_paths B ha C.penalty_pos.le hn r
    have hn' := hL.trans_le (hM.trans hn.le)
    let R := exp (C.size*M+a*n+C.penalty*r)
    have hr : 0 ≤ R := (exp_pos _).le
    have h1 : ((C.pool 1).card:ℝ) * (C.paths B (n-1) (r-1)).card ≤ (1/2)*R := by
      refine (mul_le_mul (C.count 1) (ih (n-1) (by omega) (r-1)) (by positivity)
        (exp_pos _).le).trans ?_
      rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div]]
      unfold R
      rw [← exp_add,← exp_add,Nat.cast_sub hn',Nat.cast_one,penalty]
      exact exp_le_exp.mpr (by linarith)
    have h2 : (∑ m ∈ Icc L M, ((C.common P b m).card:ℝ) * (C.paths B (n-m) r).card)
        ≤ (1/2)*R := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs M) hr)
      rw [sum_mul]
      apply sum_le_sum
      intro m hm
      obtain ⟨hm0,hm1⟩ := mem_Icc.mp hm
      refine (mul_le_mul (C.common_size P b m) (ih (n-m) (by omega) r) (by positivity)
        (exp_pos _).le).trans_eq ?_
      unfold R
      rw [← exp_add,← exp_add,Nat.cast_sub (hm1.trans hn.le)]
      congr 1
      ring
    exact (C.path_step P hn' hn.le L b r).trans ((add_le_add h1 h2).trans_eq
      (by change (1/2)*R + (1/2)*R = R; ring))

end Code
end
end Astra.Stationary
