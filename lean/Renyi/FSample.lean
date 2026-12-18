import Renyi.FTest

/-! # Uniform sampling over many starting positions -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {I W A B : Type} [Fintype I] [Fintype W] [Nonempty I] [Nonempty W]

def uniformPair (I W : Type) [Fintype I] [Fintype W] [Nonempty I] [Nonempty W] :=
  (Law.uniform I).prod (Law.uniform W)
lemma uniformPair_full : (uniformPair I W).Full :=
  Law.prod_full _ _ Law.uniform_full Law.uniform_full

lemma lower_sample (c : I × W → A) (d : I × W → B)
    (hc : ∀ i x y, c (i,x) = c (i,y))
    (hd : ∀ i, Function.Injective fun x => d (i,x)) :
    log (Fintype.card W) ≤ (uniformPair I W).CI c d := by
  let P := Law.uniform I
  let Q := Law.uniform W
  have hp : P.Full := Law.uniform_full
  have h : Reads (Prod.fst : I × W → I) c := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change i = j at he
    subst j
    exact hc i x y
  refine le_trans ?_ ((uniformPair I W).CI_reduces uniformPair_full h d)
  have he (x : I × W) : (uniformPair I W).inc Prod.fst d x = log (Fintype.card W) := by
    rcases x with ⟨i,x⟩
    have hh : Q.cell (fun z => d (i,z)) x = (Fintype.card W:ℝ)⁻¹ := by
      simp [Law.cell,Information.mass,(hd i).eq_iff,Q,Law.uniform]
    rw [uniformPair,Law.inc,Law.prob,Law.chance,P.prod_first Q,P.prod_cell Q,
      mul_div_cancel_left₀ _ (hp _).ne',hh,log_inv,neg_neg]
  exact le_of_eq (by rw [Law.CI,funext he,Law.const])

lemma sum_flags {ι : Type} (s : Finset ι) (a : ι → Prop) [DecidablePred a] :
    ∑ x ∈ s, flag (a x) = ((s.filter a).card:ℝ) := by
  rw [← show ∑ _x ∈ s.filter a, (1:ℝ) = ((s.filter a).card:ℝ) by simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : a x <;> simp [h]

lemma uniform_mask (s : Finset ℕ) (k : I → ℕ) (hk : Function.Injective k) (j : ℕ) :
    (uniformPair I W).pr (fun y => k y.1 + j ∈ s) ≤ (s.card:ℝ)/Fintype.card I := by
  let f := fun i => k i + j
  have hh := card_le_card_of_injOn (s := univ.filter (fun i => f i ∈ s)) (t := s) f
    (fun i hi => (mem_filter.mp hi).2)
    (fun i _ i' _ he => hk (Nat.add_right_cancel he))
  rw [Law.pr,uniformPair,Law.prod_E]
  simp only [Law.const]
  change (Law.uniform I).pr (fun i => f i ∈ s) ≤ _
  unfold Law.pr Law.E Law.uniform
  rw [← mul_sum,sum_flags,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)

lemma mask_squared (s : Finset ℕ) (k : I → ℕ) (hk : Function.Injective k)
    (a : ℕ → I × W → Prop) (J : Finset ℕ) {B E : ℝ}
    (hB : ∀ x, ∑ j ∈ J, flag (a j x) ≤ B)
    (hE : ∀ x, ∑ j ∈ J, flag (a j x ∧ k x.1+j ∉ s) ≤ E) :
    ∑ j ∈ J, ((uniformPair I W).pr (a j))^2 ≤ (s.card:ℝ)/Fintype.card I*B + E := by
  let R := uniformPair I W
  let e := fun j (x : I × W) => a j x ∧ k x.1+j ∉ s
  let b := (s.card:ℝ)/Fintype.card I
  have h1 (j : ℕ) : R.pr (a j) ≤ b + R.pr (e j) := by
    refine le_trans (prob_le R ?_) ((union_le R _ _).trans
      (add_le_add (uniform_mask s k hk j) le_rfl))
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  have h2 (j : ℕ) : R.pr (a j)^2 ≤ b*R.pr (a j) + R.pr (e j) := by
    rw [sq]
    refine (mul_le_mul_of_nonneg_right (h1 j) (prob_nn ..)).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (prob_nn ..) (prob_one ..))
  refine (sum_le_sum (fun i _ => h2 i)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  unfold Law.pr
  rw [← R.sumE,← R.sumE]
  exact add_le_add (mul_le_mul_of_nonneg_left (R.le hB) (by positivity)) (R.le hE)

end
end Astra.Free
