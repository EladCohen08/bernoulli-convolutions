import Renyi.SqCharge

/-! # Rare transitions carry arbitrarily little entropy per unit cost -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A : Type} [Fintype Ω] {P : Law Ω} {c : ℕ → Ω → A} {f : ℕ → Ω → ℝ}
    {B L S j n : ℕ} {M a D : ℝ}

def W (P : Law Ω) (f : ℕ → Ω → ℝ) (n : ℕ) := ∑ i ∈ range n, P.E (f i)
def rebate (P : Law Ω) (c : ℕ → Ω → A) (f : ℕ → Ω → ℝ) (n j : ℕ) (x : Ω) :=
  (P.given (c j) x).E (bill f n j) * price P c x j

lemma rebate_nn (hf : ∀ i x, 0 ≤ f i x) (hp : P.Full) (c : ℕ → Ω → A)
    (n j : ℕ) (x : Ω) : 0 ≤ rebate P c f n j x :=
  mul_nonneg (Law.nonneg _ (bill_nn hf n j)) (inv_pos.mpr (P.chance_pos hp _ _ _)).le

lemma rebate_le (h : Tree c M) (hf : ∀ i x, 0 ≤ f i x) (hp : P.Full)
    (hm : 0 < M) (n : ℕ) :
    P.E (fun x => ∑ j ∈ range n, rebate P c f n j x) ≤ M * W P f n := by
  rw [P.sumE]
  refine (sum_le_sum (s := range n) fun j _ => P.pay_given hp (h.nested j) (h.width j)
      (bill_nn hf n j)).trans ?_
  rw [← mul_sum,← P.sumE,W,← P.sumE]
  exact mul_le_mul_of_nonneg_left (P.mono (bill_le hf n)) hm.le

lemma chance_small (h : Tree c M) (hP : P.Full) (hb : 4 ≤ B)
    (x : Ω) (hs : 2 ≤ severity P c B x j) :
    P.chance (c j) (c (j+1)) x ≤ 1/2 := by
  have hp := budget h hP hb x j
  have h2 : (2:ℝ) ≤ rad B (severity P c B x j) := by
    exact_mod_cast hs.trans (rad_gt hb _).le
  have hh := h2.trans (le_self_pow₀ (by linarith) (show (16:ℕ) ≠ 0 by norm_num))
  have h3 := hh.trans hp
  unfold price at h3
  rw [← one_div,le_div_iff₀ (P.chance_pos hP _ _ _)] at h3
  linarith

namespace Spread
variable (hspr : Spread c f B L a D)
include hspr

lemma charge_event (h : Tree c M) (hp : P.Full) (hm : 0 < M)
    (hs : 6 ≤ S) (hsm : 12*M ≤ S) (hsd : 6*(M*a*D) ≤ S) (hL : L ≤ S)
    (x : Ω) (hj : j ∈ events B S n (severity P c B x)) :
    let s := severity P c B x
    let J := events B S n s
    M * a * (usable B s J j).card ≤
      2 * (M * (∑ i ∈ kept B s J j, f i x) + rebate P c f n j x) := by
  intro s J
  let R := M*a*(usable B s J j).card
  let X := M * (∑ i ∈ kept B s J j, f i x)
  let Q := P.given (c j) x
  have ha := hspr.apos
  have hR : 0 ≤ R := by unfold R; positivity
  have hX : 0 ≤ X := mul_nonneg hm.le (sum_nonneg fun i _ => hspr.pos i x)
  have h0 : 0 ≤ price P c x j := (inv_pos.mpr (P.chance_pos hp _ _ _)).le
  have hx : Q.E (fun y => R - R * flag (c (j+1) y = c (j+1) x)) ≤
      Q.E (fun y => X + bill f n j y * price P c x j) := by
    refine P.given_mono hp fun y hy => ?_
    by_cases he : c (j+1) y = c (j+1) x
    · rw [flag_true he,mul_one,sub_self]
      exact add_nonneg hX (mul_nonneg (bill_nn hspr.pos n j y) h0)
    rw [flag_false he,mul_zero,sub_zero]
    exact hspr.charge_path hm hsm hsd hL hj (budget h hp hspr.base x j) x y hy he
  rw [Q.sub,Q.const,Q.mul,Q.add,Q.const,Q.mul'] at hx
  have h1 : Q.E (fun y => flag (c (j+1) y = c (j+1) x)) ≤ 1/2 := by
    have h2 := chance_small h hp hspr.base x
      (show 2 ≤ severity P c B x j from le_trans (by omega) (event_mem hj).2.1)
    exact (P.chance_test hp (h.nested j) x).trans_le h2
  change R ≤ 2 * (X + Q.E (bill f n j) * price P c x j)
  linarith only [hx,mul_le_mul_of_nonneg_left h1 hR]

lemma charge_total (h : Tree c M) (hp : P.Full) (hm : 0 < M)
    (hs : 6 ≤ S) (hsm : 12*M ≤ S) (hsd : 6*(M*a*D) ≤ S) (hL : L ≤ S)
    (n : ℕ) (x : Ω) :
    M * a * (∑ j ∈ events B S n (severity P c B x), (severity P c B x j:ℝ)) ≤
      4 * (M * (∑ i ∈ range n, f i x) + ∑ j ∈ range n, rebate P c f n j x) := by
  let s := severity P c B x
  let J := events B S n s
  have h1 := sum_le_sum (s := J) fun j hj => hspr.charge_event h hp hm hs hsm hsd hL x hj
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at h1
  have hh : (∑ j ∈ J, (s j:ℝ)) ≤ 2 * ∑ j ∈ J, ((usable B s J j).card:ℝ) := by
    exact_mod_cast (events_proper hspr.base (show 2 ≤ S by omega) n s).pack
  have h2 := hspr.kept_total x S n s
  have h3 := sum_le_sum_of_subset_of_nonneg
    (show J ⊆ range n from filter_subset ..)
    (f := fun j => rebate P c f n j x) (fun j _ _ => rebate_nn hspr.pos hp c n j x)
  have ha := hspr.apos
  dsimp only [J,s] at *
  linarith only [h1,h3,mul_le_mul_of_nonneg_left hh (mul_pos hm ha).le,
    mul_le_mul_of_nonneg_left h2 hm.le]

theorem marked_total (h : Tree c M) (hp : P.Full) (hm : 0 < M)
    (hs : 6 ≤ S) (hsm : 12*M ≤ S) (hsd : 6*(M*a*D) ≤ S) (hL : L ≤ S)
    (n : ℕ) :
    a * P.E (fun x => ∑ j ∈ range n, marked S (severity P c B x j)) ≤
      16 * W P f n + a * (2*M) := by
  have h1 := P.mono (hspr.charge_total h hp hm hs hsm hsd hL n)
  rw [P.mul,P.mul,P.add,P.mul,P.sumE] at h1
  have h2 := rebate_le h hspr.pos hp hm n
  have h3 := retain h hp hspr.base hs hm hsm n
  apply le_of_mul_le_mul_left _ hm
  unfold W at *
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (mul_pos hm hspr.apos).le]

theorem rare (h : Tree c M) (hp : P.Full) (hm : 0 < M)
    (hs : 6 ≤ S) (hsm : 12*M ≤ S) (hsd : 6*(M*a*D) ≤ S) (hL : L ≤ S)
    (n : ℕ) :
    let T := 64 * log B * S
    let g := fun j => P.gain (c j) (c (j+1))
    (∑ j ∈ range n, P.E fun x => flag (T ≤ g j x) * g j x) ≤
      (2048 * log B / a) * W P f n + 256 * log B * M := by
  intro T g
  have hb := hspr.base
  have ha := hspr.apos
  have h1 := hspr.marked_total h hp hm hs hsm hsd hL n
  have h2 : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  rw [← P.sumE]
  refine (P.mono (g := fun x => ∑ j ∈ range n,
      128 * log B * marked S (severity P c B x j))
      (fun x => sum_le_sum fun j _ => gain_le hb (by omega : 1 ≤ S))).trans ?_
  simp_rw [← mul_sum]
  rw [P.mul]
  apply le_of_mul_le_mul_left _ ha
  field_simp
  linarith only [h1]

end Spread
end
end Astra.Square
#print axioms Astra.Square.Spread.rare
