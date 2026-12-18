import Renyi.RLoss
import Renyi.SqAdd

/-! # Sparse addition, with the initial uncertainty charged separately -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section
variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {a β C T w δ R b D : ℝ}
    {z : (ι → Ω) → Z} {approx : ℕ → Z → ℝ} {B L S m n : ℕ}

def first (P : Law Ω) (X : Ω → ℝ) := P.H (fun x => ⌊X x⌋)

def baseCharge (β : ℝ) (B : ℕ) := log 2 + 2 * (256 * log B * width β)

lemma total_loss (hp : P.Full) (hb : 1 < β) (ha : Good a)
    (hc : Controls k C)
    (hspr : Spread (prev a β X) (nextCost k β X) B L b D)
    (hs : 6 ≤ S) (hsm : 12*width β ≤ S) (hsd : 6*(width β*b*D) ≤ S) (hL : L ≤ S)
    (hm : 0 < m) (hr : 0 ≤ R) (hd : 0 ≤ δ)
    (hδ : ∀ j < n, Fintype.card ι * P.E (costs k β X j) ≤ δ)
    (hz : ∀ j < n, ∀ x, |(∑ l, steps β X (j+1) (x l)) - approx j (z x)| ≤ mesh m)
    (hbound : (∑ j ∈ range n, border P a (mesh m) β X (j+1)) ≤
      (64*C/m)*W P (costs k β X) (n+1)) (i : ι) :
    ∑ j ∈ range (n+1), loss P a β X z j i ≤
      first P X + baseCharge β B + tax β C b δ R B S m * W P (costs k β X) (n+1) := by
  let T := threshold B S
  let U := overhead β C δ R (mesh m)
  have h1 := sum_le_sum (s := range n) fun j hj =>
    charge_next hp hb ha hc i (hδ j (mem_range.mp hj)) (mesh_bounds hm).1
      (hz j (mem_range.mp hj)) (threshold_high hspr.base hs) hr
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h1
  have h2 := tail_rare hp hb ha hc.pos hspr hs hsm hsd hL n
  have h3 := mul_le_mul_of_nonneg_left (engaged_sum hp hb ha hc X T n)
    (show 0 ≤ U from overhead_nn hb hc.const hd hr)
  have h4 := mul_le_mul_of_nonneg_left hbound hr
  have h5 := zero_cost hp ha β X z i
  rw [sum_range_succ']
  unfold first baseCharge tax
  unfold T U at h3
  unfold rareBill threshold at *
  linarith only [h1,h2,h3,h4,h5]

variable {ε : ℝ}
omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem retain (hb : 1 < β) (hc : Controls k C) (hw : RapidWindows β k)
    (he : 0 < ε) :
    ∃ w δ F : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < δ ∧
      ∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
        (P : Law Ω), P.Full → ∀ X : Ω → ℝ,
        ∀ n : ℕ, (∀ j < n, Fintype.card ι * P.E (costs k β X j) ≤ δ) →
        Fintype.card ι * P.H (fun x => ⌊steps β X n x⌋) ≤
          (P.iid ι).H (snapshot β w X n) +
          Fintype.card ι * (first P X + F + ε * W P (costs k β X) (n+1)) := by
  let U := 16384/ε
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨B,L,hB,hwin⟩ := hw U hU
  have hlog : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  let b := U * log B
  have hpos : 0 < b := mul_pos hU hlog
  have h1 : 2 * (2048 * log B / b) ≤ ε/4 := by
    unfold b U
    apply le_of_eq
    field_simp
    ring
  obtain ⟨S,hS⟩ := exists_nat_gt
    (max (max 6 (L:ℝ)) (max (12 * width β) (6 * (width β * b * (64*C)))))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hS
  have hs : 6 ≤ S := by exact_mod_cast hS.1.1.le
  have hL : L ≤ S := by exact_mod_cast hS.1.2.le
  obtain ⟨R,m,δ,hr,hm,hd,ht⟩ := choose_tax hb hc.const he S h1
  have hmesh := mesh_bounds hm
  refine ⟨mesh m,δ,log 2 + baseCharge β B,hmesh.1,by linarith [hmesh.2],hd,?_⟩
  intro Ω ι _ _ _ P hp X n hδ
  obtain ⟨a,ha,hborder⟩ := border_exists hc P β X n hm
  have hspr := tail_spread (X := X) hb ha hc hB hpos hwin
  have hf := total_loss hp hb ha hc hspr hs hS.2.1.le hS.2.2.le hL hm hr hd.le hδ
    (approx := fun j t => mesh m * t / β^(n-(j+1))) (z := snapshot β (mesh m) X n)
    (snapshot_close hb hmesh.1 X n) hborder
  apply (entropy_from_loss hp ha β X n (snapshot β (mesh m) X n) hf).trans
  rw [← add_assoc (log 2),add_comm (log 2) (first P X + _),add_assoc (first P X),add_comm (baseCharge β B)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (W_nn _ hc _ _ _))) (by positivity))

end
end Astra.Translate
