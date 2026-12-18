import Renyi.MFrequencies
import Renyi.SqLaw

/-! # A comparison law on words with prescribed common labels

A common label receives its weight on one representative. A small
positive background weight on all words allows every path to be encoded.
-/
open Real Finset
open scoped Classical
namespace Astra.Stationary
open Square
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {v : X → ℝ} {G : Finset ℝ}
    {b c N η : ℝ}

omit [Fintype X] in
lemma rep_eq {z : ℝ} (h : z ∈ Set.range v) : v (Function.invFun v z) = z :=
  Function.invFun_eq h

lemma flat_law (hG : ∀ z ∈ G, z ∈ Set.range v)
    (he : 0 < η) (hb : η * exp b ≤ G.card)
    (hc : (G.card : ℝ) ≤ exp c) (hn : (Fintype.card X : ℝ) ≤ exp N) (hp : 0 ≤ c) :
    ∃ R : Law X, R.Full ∧ (∀ x, R.cell v x ≤ (2/η)*exp (-b)) ∧
      (∀ z ∈ G, exp (-c)/2 ≤ R.w (Function.invFun v z)) ∧
      (∀ x, exp (-(c+N))/2 ≤ R.w x) := by
  let g (z : ℝ) (x : X) := if x = Function.invFun v z then exp (-c) else 0
  let W (x : X) := exp (-(c+N)) + ∑ z ∈ G, g z x
  have hg (z : ℝ) (x : X) : 0 ≤ g z x := by unfold g; split <;> positivity
  have hw (x : X) : exp (-(c+N)) ≤ W x :=
    le_add_of_nonneg_right (sum_nonneg (fun z _ => hg z x))
  let D := ∑ x, W x
  have hd : D = Fintype.card X * exp (-(c+N)) + G.card * exp (-c) := by
    unfold D W
    rw [sum_add_distrib,sum_comm (s := univ) (t := G)]
    simp [g]
  have hl : η * exp b * exp (-c) ≤ D := by
    rw [hd]
    exact (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans (le_add_of_nonneg_left (by positivity))
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hu : Fintype.card X * exp (-(c+N)) ≤ exp (-c) := by
    refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hu' : D ≤ 2 := by
    have h1 := hu.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
    have h2 : G.card * exp (-c) ≤ 1 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
      exact hc
    rw [hd]
    linarith
  let R : Law X := {
    w := fun x => W x / D
    pos := fun x => (div_pos ((exp_pos _).trans_le (hw x)) hD).le
    total := by rw [← sum_div]; exact div_self hD.ne' }
  refine ⟨R,fun x => div_pos ((exp_pos _).trans_le (hw x)) hD,?_,?_,?_⟩
  · intro x
    have ht : ∑ y, W y * flag (v y = v x) ≤ 2 * exp (-c) := by
      unfold W
      simp only [add_mul,sum_add_distrib,sum_mul]
      rw [sum_comm (s := univ) (t := G),two_mul]
      apply add_le_add
      · refine le_trans (b := ∑ _ : X, exp (-(c+N))) ?_ (by simpa using hu)
        exact sum_le_sum fun y _ => mul_le_of_le_one_right (exp_pos _).le (flag_one _)
      refine le_trans (b := ∑ z ∈ G, if z = v x then exp (-c) else 0) ?_ ?_
      · apply sum_le_sum
        intro z hz
        simp only [g,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,rep_eq (hG z hz)]
        by_cases h : z = v x <;> simp [h]
      rw [sum_ite_eq']
      split <;> first | exact le_rfl | positivity
    rw [Law.cell_eq]
    change (∑ y, W y / D * flag (v y = v x)) ≤ _
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right ht hD.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans_eq ?_
    rw [exp_neg b]
    field_simp
  · intro z hz
    refine (div_le_div_of_nonneg_left (exp_pos _).le hD hu').trans
      (div_le_div_of_nonneg_right ?_ hD.le)
    refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    exact (show exp (-c) = g z (Function.invFun v z) by simp [g]).trans_le
      (single_le_sum (f := fun t => g t (Function.invFun v z)) (fun t _ => hg t _) hz)
  · intro x
    exact (div_le_div_of_nonneg_left (exp_pos _).le hD hu').trans
      (div_le_div_of_nonneg_right (hw x) hD.le)

end
end Astra.Stationary
