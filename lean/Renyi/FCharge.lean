import Renyi.FBasic

/-! # Conditional code lengths for a prediction made on a selected event -/
open Finset Real
open scoped Classical
namespace Astra.Free
open Square
noncomputable section
variable {Ω A B : Type} [Fintype Ω] {P : Law Ω} {c : Ω → A} {d u : Ω → B}
    {S : Ω → Prop} {M e D : ℝ}

def charge (P : Law Ω) (c : Ω → A) (d : Ω → B) (S : Ω → Prop) :=
  P.E (fun x => flag (S x) * P.inc c d x)

lemma charge_le (hp : P.Full) (hc : Reads c S) (hu : Reads c u) (r : ℝ)
    (hw : ∀ x, ((branch c d x).card:ℝ) ≤ M) :
    charge P c d S ≤ r * P.pr (fun x => S x ∧ d x ≠ u x) + exp (-r)*M * P.pr S := by
  have hs : Reads c (fun x => flag (S x)) :=
    fun x y he => congrArg flag (hc x y he)
  simp only [charge,Law.pr,flag_and]
  rw [← P.tower_mul hp hs,← P.tower_mul hp hs (fun x => flag (d x ≠ u x)),
    ← P.mul,← P.mul,← P.add]
  apply P.mono
  intro x
  have he := P.predict_cond hp c d x (u x) r
  have hh : (P.given c x).pr (fun y => d y ≠ u x) =
      (P.given c x).E (fun y => flag (d y ≠ u y)) := by
    apply P.given_cong hp
    intro y hy
    rw [hu y x hy]
  rw [hh] at he
  by_cases ha : S x
  · rw [flag_true ha,one_mul,one_mul,mul_one]
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw x) (exp_pos _).le))
  simp [ha]

lemma charge_one (hp : P.Full) (hc : Reads c S) (hu : Reads c u)
    (hw : ∀ x, ((branch c d x).card:ℝ) ≤ M) :
    charge P c d S ≤ M * P.pr S := by
  simpa only [zero_mul,neg_zero,exp_zero,one_mul,zero_add] using charge_le hp hc hu 0 hw

lemma charge_small (hp : P.Full) (hc : Reads c S) (hu : Reads c u)
    (hw : ∀ x, ((branch c d x).card:ℝ) ≤ M) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (he : 0 ≤ e) (he' : e ≤ 1)
    (hb : P.pr (fun x => S x ∧ d x ≠ u x) ≤ D*e^2) :
    charge P c d S ≤ (D+M)*e := by
  have ht (r : ℝ) (hr : 0 ≤ r) :
      charge P c d S ≤ r*(D*e^2) + exp (-r)*M := by
    refine (charge_le hp hc hu r hw).trans (add_le_add
      (mul_le_mul_of_nonneg_left hb hr) ?_)
    exact mul_le_of_le_one_right (by positivity) (prob_one ..)
  rcases he.eq_or_lt with rfl|he
  · by_contra! ha
    rw [mul_zero] at ha
    let r := M / charge P c d S
    have hm : 0 ≤ r := div_nonneg hM ha.le
    have h1 := ht r hm
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,zero_add,exp_neg,inv_mul_eq_div] at h1
    have h2 := (le_div_iff₀ (exp_pos _)).mp h1
    have h3 : r+1 ≤ M / charge P c d S := (add_one_le_exp _).trans
      ((le_div_iff₀' ha).mpr h2)
    exact (lt_add_one r).not_ge h3
  have h := ht (-log e) (neg_nonneg.mpr (log_nonpos he.le he'))
  rw [neg_neg,exp_log he] at h
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at h1
  have hh : -log e ≤ e⁻¹ := by linarith
  refine h.trans ?_
  have hz := mul_le_mul_of_nonneg_right hh (show 0 ≤ D*e^2 by positivity)
  refine (add_le_add hz le_rfl).trans_eq ?_
  field_simp

lemma split_charge (P : Law Ω) (c : Ω → A) (d : Ω → B)
    (S T : Ω → Prop) :
    P.CI c d = charge P c d S + charge P c d (fun x => ¬S x ∧ T x) +
               charge P c d (fun x => ¬S x ∧ ¬T x) := by
  unfold charge Law.CI
  rw [← P.add,← P.add]
  apply P.cong
  intro x
  by_cases hs : S x <;> by_cases ht : T x <;> simp [hs,ht]

end
end Astra.Free
