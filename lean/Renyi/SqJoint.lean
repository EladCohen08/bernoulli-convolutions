import Renyi.SqPredict

/-! # Joint entropy, conditional subadditivity and prediction on a finite tree -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A B C ι : Type} [Fintype Ω]

namespace Law
variable (P : Law Ω)

lemma CI_card (hp : P.Full) (c : Ω → A) (d : Ω → B) {M : ℝ}
    (hm : 0 < M) (hw : ∀ x, ((branch c d x).card:ℝ) ≤ M) :
    P.CI c d ≤ log M := by
  rw [CI,← P.tower hp c]
  apply le
  intro x
  have h := P.cond_gibbs hp c d x (fun _ => M⁻¹) (fun _ _ => inv_pos.mpr hm)
  rw [log_inv,neg_neg,const,sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
  linarith only [h,(div_le_one hm).mpr (hw x)]

lemma H_const (a : A) : P.H (fun _ => a) = 0 := by
  have he (x : Ω) : P.cell (fun _ => a) x = 1 := by simp [cell,Information.mass,P.total]
  unfold H info
  simp [he]
lemma CI_trivial (hp : P.Full) (c : Ω → A) (d : Ω → B) (hd : Reads c d) :
    P.CI c d = 0 := by
  rw [P.CI_eq hp,P.H_eq hp ((reads_id c).both hd) (pair_left c d),sub_self]
lemma CI_le_H (hp : P.Full) (c : Ω → A) (d : Ω → B) :
    P.CI c d ≤ P.H d := by
  refine (P.CI_reduces hp (c := fun _ => ()) (e := c) (fun _ _ _ => rfl) d).trans_eq ?_
  rw [P.CI_refined hp (fun _ _ _ => rfl),P.H_const,sub_zero]

lemma H_split (hp : P.Full) (c : Ω → A) (d : Ω → B) :
    P.H d ≤ P.H c + P.CI c d := by
  rw [P.CI_eq hp,add_sub_cancel]
  exact P.H_mono hp (pair_right c d)

lemma CI_many_set (hp : P.Full) (c : Ω → A) (d : ι → Ω → B) (s : Finset ι) :
    P.CI c (fun x i => if i ∈ s then some (d i x) else none) ≤
      ∑ i ∈ s, P.CI c (d i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact (P.CI_trivial hp _ _ (by intro x y _; simp)).le
  | @insert i s hi ih =>
    let f := fun (x : Ω) (j : ι) => if j ∈ s then some (d j x) else none
    rw [sum_insert hi]
    refine le_trans (le_of_eq (P.CI_eq_of hp c (e := pair (d i) f) ?_ ?_))
      ((P.CI_subadd hp c (d i) f).trans (add_le_add le_rfl ih))
    · intro x y _ he
      obtain ⟨he1,he2⟩ := Prod.mk.inj he
      funext j
      by_cases hj : j = i
      · subst j
        simp [he1]
      simpa [hj,f] using congrFun he2 j
    intro x y _ he
    apply Prod.ext
    · simpa [pair] using congrFun he i
    change f x = f y
    funext j
    by_cases hj : j = i
    · simp [f,hj,hi]
    simpa [hj,f] using congrFun he j

lemma CI_many [Fintype ι] (hp : P.Full) (c : Ω → A) (d : ι → Ω → B) :
    P.CI c (fun x i => d i x) ≤ ∑ i, P.CI c (d i) := by
  refine (P.CI_eq_of hp c ?_ ?_).trans_le (P.CI_many_set hp c d univ)
  · intro x y _ h
    funext i
    simpa using congrFun h i
  intro x y _ h
  funext i
  simpa using congrArg some (congrFun h i)

lemma CI_path (hp : P.Full) (z : Ω → B) (c : ℕ → Ω → A) (ht : ∀ j, Reads (c (j+1)) (c j))
    (h0 : ∀ x y, c 0 x = c 0 y) (n : ℕ) :
    P.CI z (c n) = ∑ j ∈ range n, P.CI (pair z (c j)) (c (j+1)) := by
  have he (j : ℕ) : P.CI (pair z (c j)) (c (j+1)) =
      P.CI z (c (j+1)) - P.CI z (c j) := by
    have h1 := P.CI_chain hp z (c j) (c (j+1))
    rw [P.CI_eq_of hp z (e := c (j+1)) (fun x y _ e => Prod.ext (ht j x y e) e)
      (fun _ _ _ e => congrArg Prod.snd e)] at h1
    linarith
  simp_rw [he]
  rw [sum_range_sub (fun j => P.CI z (c j)),P.CI_trivial hp z (c 0)
    (fun x y _ => h0 x y),sub_zero]

lemma H_path [Fintype ι] (hp : P.Full) (z : Ω → B) (c : ℕ → ι → Ω → A)
    (ht : ∀ j i, Reads (c (j+1) i) (c j i)) (h0 : ∀ x y i, c 0 i x = c 0 i y) (n : ℕ) :
    P.H (fun x i => c n i x) ≤ P.H z +
      ∑ j ∈ range n, ∑ i, P.CI (pair z (fun x i => c j i x)) (c (j+1) i) := by
  let t := fun (j : ℕ) (x : Ω) (i : ι) => c j i x
  have he (j : ℕ) : Reads (t (j+1)) (t j) :=
    fun x y e => funext fun i => ht j i x y (congrFun e i)
  refine (P.H_split hp z (t n)).trans (add_le_add le_rfl ?_)
  rw [P.CI_path hp z t he (fun x y => funext (h0 x y)) n]
  exact sum_le_sum fun j _ => P.CI_many hp _ (c (j+1))

end Law
end
end Astra.Square
