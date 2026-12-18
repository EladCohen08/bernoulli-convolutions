import Renyi.SqLossSum

/-!
# Sparse independent addition retains information

All inputs and observations are finite laws. The constants are uniform
in the number of copies, the trajectory length and the initial law.
-/
open Real Finset Filter
open scoped Classical Topology
namespace Astra.Square
noncomputable section

def RapidWindows (β : ℝ) (k : ℝ → ℝ) :=
  ∀ U : ℝ, 0 < U → ∃ B L : ℕ, 4 ≤ B ∧ Windows β k B L (U * log B)

def snapshot {Ω ι : Type} [Fintype ι] (β w : ℝ) (X : Ω → ℝ) (n : ℕ) (x : ι → Ω) :=
  ⌊(∑ i, steps β X n (x i)) / w⌋

variable {β C ε : ℝ} {k : ℝ → ℝ}

lemma choose_tax (hb : 1 < β) (hc : 0 < C) (he : 0 < ε)
    {B : ℕ} (S : ℕ) {b : ℝ} (h1 : 2*(2048 * log B/b) ≤ ε/4) :
    ∃ (R : ℝ) (m : ℕ) (δ : ℝ), 0 ≤ R ∧ 0 < m ∧ 0 < δ ∧ tax β C b δ R B S m ≤ ε := by
  let K := 2 * exp (threshold B S) * pen β C
  have hK : 0 < K := mul_pos (by positivity) (pen_pos hb hc)
  have hw := width_pos β
  let R := |log ((width β * K) / (ε / 4))| + 1
  have hr : 0 < R := by unfold R; positivity
  have h2 : exp (-R) * width β * K ≤ ε/4 := by
    have ht : log (width β * K / (ε/4)) ≤ R :=
      le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
    rw [log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity)] at ht
    rw [exp_neg,mul_assoc,inv_mul_le_iff₀ (exp_pos _)]
    exact ht
  obtain ⟨m,hm⟩ := exists_nat_gt (R * (64*C) / (ε/4))
  have hm0 : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hm0
  have h4 : R * (64*C/m) ≤ ε/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hm0]
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  let δ := (ε/4) * (mesh m)^2 / (R * pen β C * K)
  have hp := pen_pos hb hc
  have hg := (mesh_bounds hm').1
  have h3 : R * pen β C * δ / (mesh m)^2 * K = ε/4 := by
    unfold δ
    field_simp
  refine ⟨R,m,δ,hr.le,hm',by unfold δ; positivity,?_⟩
  unfold tax overhead
  change 2 * _ + (_ + _) * K + _ ≤ _
  linarith only [h1,h2,h3,h4,he]

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {P : Law Ω} {X : Ω → ℝ}

omit [Fintype Ω] [DecidableEq ι] in
lemma snapshot_close (hb : 1 < β) {w : ℝ} (hw : 0 < w) (X : Ω → ℝ)
    (n j : ℕ) (hj : j < n) (x : ι → Ω) :
    |(∑ i, steps β X (j+1) (x i)) -
      (w * snapshot β w X n x) / β^(n-(j+1))| ≤ w := by
  let D := β^(n-(j+1))
  let t := ∑ i, steps β X n (x i)
  let z : ℝ := snapshot β w X n x
  have hd : 1 ≤ D := one_le_pow₀ hb.le
  have hd0 : 0 < D := by linarith
  have he : (∑ i, steps β X (j+1) (x i)) = t/D := by
    apply (eq_div_iff hd0.ne').mpr
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold steps D
    rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hj]
  have ht : z ≤ t/w := Int.floor_le _
  have ht' : t/w < z+1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hw] at ht
  rw [div_lt_iff₀ hw] at ht'
  rw [he]
  change |t/D - w*z/D| ≤ w
  rw [← sub_div,abs_div,abs_of_pos hd0,div_le_iff₀ hd0]
  exact le_trans (abs_le.mpr (show -w ≤ t-w*z ∧ t-w*z ≤ w by constructor <;> linarith))
    (le_mul_of_one_le_right hw.le hd)

lemma W_nn (P : Law Ω) (hc : Controls k C) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :
    0 ≤ W P (costs k β X) n := sum_nonneg fun _ _ => P.nonneg fun _ => hc.pos _

/-- The main entropy estimate. The support of X is in [-1,1].
The output records the sum of the final positions at mesh w. -/
theorem informative_add (hb : 1 < β) (hc : Controls k C) (hw : RapidWindows β k)
    (he : 0 < ε) :
    ∃ w δ F : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < δ ∧
      ∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
        (P : Law Ω), P.Full → ∀ X : Ω → ℝ, (∀ x, |X x| ≤ 1) →
        ∀ n : ℕ, (∀ j < n, Fintype.card ι * P.E (costs k β X j) ≤ δ) →
        Fintype.card ι * P.H (fun x => ⌊steps β X n x⌋) ≤
          (P.iid ι).H (snapshot β w X n) +
          Fintype.card ι * (F + ε * W P (costs k β X) (n+1)) := by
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
  refine ⟨mesh m,δ,log 2 + fee β B,hmesh.1,by linarith [hmesh.2],hd,?_⟩
  intro Ω ι _ _ _ P hp X hx n hδ
  obtain ⟨a,ha,hborder⟩ := border_exists hc P β X n hm
  have hspr := code_spread hb ha hx hc hB hpos hwin
  have hf := loss_sum hp hb ha hx hc hspr hs hS.2.1.le hS.2.2.le hL hm hr hd.le hδ
    (approx := fun j t => mesh m * t / β^(n-(j+1))) (z := snapshot β (mesh m) X n)
    (snapshot_close hb hmesh.1 X n) hborder
  apply (entropy_from_loss hp ha β X n (snapshot β (mesh m) X n) hf).trans
  rw [← add_assoc (log 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (W_nn _ hc _ _ _))) (by positivity))

end
end Astra.Square
#print axioms Astra.Square.informative_add
