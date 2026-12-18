import Renyi.SqLoss

/-! # Summing the loss over all levels and all independent summands -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {a β C T w δ R b D : ℝ}
    {z : (ι → Ω) → Z} {approx : ℕ → Z → ℝ} {B L S m n : ℕ}

def threshold (B S : ℕ) : ℝ := 64 * log B * S
def tax (β C b δ R : ℝ) (B S m : ℕ) :=
  2 * (2048 * log B / b) +
  overhead β C δ R (mesh m) * (2 * exp (threshold B S) * pen β C) +
  R * (64*C/m)

def fee (β : ℝ) (B : ℕ) := log (width β) + 2 * (256 * log B * width β)

lemma threshold_high (hb : 4 ≤ B) (hs : 6 ≤ S) : 1 ≤ threshold B S := by
  have h : (4:ℝ) ≤ B := by exact_mod_cast hb
  have hl : 1/2 ≤ log B := by
    have hB : 0 < (B:ℝ) := by linarith
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr hB)
    rw [log_inv,← one_div] at h1
    linarith [(div_le_iff₀ hB).mpr (by linarith : (1:ℝ) ≤ 1/2 * B)]
  have hs' : (6:ℝ) ≤ S := by exact_mod_cast hs
  unfold threshold
  nlinarith

lemma overhead_nn (hb : 1 < β) (hc : 0 < C) (hδ : 0 ≤ δ) (hr : 0 ≤ R) :
    0 ≤ overhead β C δ R w := by
  unfold overhead
  have := width_pos β
  have := pen_pos hb hc
  positivity

lemma loss_sum (hp : P.Full) (hb : 1 < β) (ha : Good a)
    (hx : ∀ x, |X x| ≤ 1) (hc : Controls k C)
    (hspr : Spread (past a β X) (costs k β X) B L b D)
    (hs : 6 ≤ S) (hsm : 12*width β ≤ S) (hsd : 6*(width β*b*D) ≤ S) (hL : L ≤ S)
    (hm : 0 < m) (hr : 0 ≤ R) (hd : 0 ≤ δ)
    (hδ : ∀ j < n, Fintype.card ι * P.E (costs k β X j) ≤ δ)
    (hz : ∀ j < n, ∀ x, |(∑ l, steps β X (j+1) (x l)) - approx j (z x)| ≤ mesh m)
    (hbound : (∑ j ∈ range n, border P a (mesh m) β X (j+1)) ≤
      (64*C/m)*W P (costs k β X) (n+1)) (i : ι) :
    ∑ j ∈ range (n+1), loss P a β X z j i ≤
      fee β B + tax β C b δ R B S m * W P (costs k β X) (n+1) := by
  let T := threshold B S
  let U := overhead β C δ R (mesh m)
  have h1 := sum_le_sum (s := range n) fun j hj =>
    loss_step hp hb ha hx hc i (hδ j (mem_range.mp hj)) (mesh_bounds hm).1
      (hz j (mem_range.mp hj)) (threshold_high hspr.base hs) hr
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h1
  have h2 := rare_steps hp hb ha hx hspr hs hsm hsd hL n
  have h3 := mul_le_mul_of_nonneg_left (engaged_sum hp hb ha hc X T n)
    (show 0 ≤ U from overhead_nn hb hc.const hd hr)
  have h4 := mul_le_mul_of_nonneg_left hbound hr
  have h5 := loss_zero hp hb ha hx z i
  rw [sum_range_succ']
  unfold fee tax
  unfold T U at h3
  unfold rareBill threshold at *
  linarith only [h1,h2,h3,h4,h5]

lemma final_floor (hp : P.Full) (a : ℝ) (ha : Good a) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :
    P.H (fun x => ⌊steps β X n x⌋) ≤ P.H (past a β X (n+1)) + log 2 := by
  apply (P.H_split hp (past a β X (n+1)) _).trans
  apply add_le_add le_rfl
  apply P.CI_card hp _ _ (by norm_num)
  intro x
  let d := digits a β X n x
  have ht : branch (past a β X (n+1)) (fun x => ⌊steps β X n x⌋) x ⊆ Icc (d-1) d := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := in_branch.mp hu
    have hh : d = symb a (steps β X n y) := (past_read hy (Nat.lt_succ_self n)).symm
    rw [hh]
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      unfold symb
      linarith [Int.floor_le (steps β X n y+a),ha.2]
    apply Int.floor_mono
    linarith [ha.1]
  refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
  rw [Int.card_Icc,show (d + 1 - (d - 1)).toNat = 2 by omega]
  norm_num

lemma entropy_from_loss (hp : P.Full) (ha : Good a) (β : ℝ) (X : Ω → ℝ) (n : ℕ)
    (z : (ι → Ω) → Z) {V : ℝ}
    (h : ∀ i, ∑ j ∈ range (n+1), loss P a β X z j i ≤ V) :
    Fintype.card ι * P.H (fun x => ⌊steps β X n x⌋) ≤
      (P.iid ι).H z + Fintype.card ι * (log 2 + V) := by
  let c := fun (j : ℕ) (i : ι) (x : ι → Ω) => past a β X j (x i)
  have ht (j : ℕ) (i : ι) : Reads (c (j+1) i) (c j i) :=
    fun _ _ e => past_nest a β X j _ _ e
  have he := (P.iid ι).H_path (P.iid_full hp) z c ht
    (fun x y i => by funext t; simp [c,past]) (n+1)
  have hx : (P.iid ι).H (fun x i => c (n+1) i x) =
      Fintype.card ι * P.H (past a β X (n+1)) := by
    simpa [c] using P.joint_entropy hp (fun _ : ι => past a β X (n+1))
  rw [hx,sum_comm] at he
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have hh := he.trans (add_le_add le_rfl hs)
  linarith only [hh,mul_le_mul_of_nonneg_left (final_floor hp a ha β X n)
    (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ Fintype.card ι)]

end
end Astra.Square
