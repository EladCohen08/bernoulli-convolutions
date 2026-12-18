import Renyi.FParameters

/-!
# Sparse dispersion above a cutoff forces low conditional entropy

The constants are uniform in the number of fine scales, the size of the
alphabet and the law used to sample the points. Exact repetitions are
allowed in every label, including the final real-valued label.
-/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {R : Law Γ}
    {β C δ : ℝ} {m n M J : ℕ} {X : Ω → ℝ} {f : Γ → Ω}
namespace Plan

variable (T : Plan β C m δ)

lemma total_price {A p D E : ℕ → ℝ}
    (ha : ∑ j ∈ Ico M J, A j ≤ allowance C T.k T.L*n)
    (hp : ∑ j ∈ Ico M J, p j ^ 2 ≤ T.ε*n)
    (hd : ∑ j ∈ Ico M J, D j ≤ reserve C T.k T.l T.L*n)
    (he : ∑ j ∈ Ico M J, E j ≤ errors C T.k T.L*n) :
    ∑ j ∈ Ico M J, price m (width β) T.R T.U T.t (A j) (p j) (D j) (E j) ≤ δ*n := by
  have hR := T.hpR
  have ht := T.hpt
  have hw := width_pos β
  have hr : 0 ≤ edgeRate m (width β) T.R T.U := by unfold edgeRate; positivity
  have hq : 0 ≤ quietRate m (width β) := by unfold quietRate; positivity
  unfold price
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    ← mul_sum,← sum_div]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hr)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd ht.le)
      (div_le_div_of_nonneg_right hp ht.le)) (by positivity)))
    (mul_le_mul_of_nonneg_left he hq)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right T.cost (Nat.cast_nonneg n))
  ring

lemma control (hp : P.Full) (hr : R.Full) (hb : 1 < β) (hn : n ≤ M)
    (hm : M ≤ J) (hJ : Resolved β X J)
    (hC : ∀ x, -log (P.w x) ≤ C*n)
    (h : ∑ j ∈ Ico M J, rate P β X T.L T.ξ R f j ^ 2 ≤ T.ε*n) :
    m * R.CI (detail β (X ∘ f) n) (X ∘ f) ≤
      (R.iid (Fin m)).H (total m (X ∘ f)) +
      m * (log 41 + (M-n:ℕ)*log β + δ*n) := by
  let A := rate P β X T.L T.η R f
  let p := rate P β X T.L T.ξ R f
  let E := escapes P β X T.L T.η R f
  let D := fun j => p j + E j + escapes P β X T.L T.ξ R f j
  have had : ∀ j ∈ Ico M J, ∀ {B : Type} (c : Γ → B), Fine β (X ∘ f) j c →
        Nonempty (Advice R β (X ∘ f) m j T.U c (A j) (p j) (D j) (E j)) :=
    fun _ _ {_} _ hf => advise hb hf T.finer T.usual T.sharp
  have hJ' : Resolved β (X ∘ f) J := fun x y hx => hJ (f x) (f y) hx
  refine (underlying_cost hr hb T.hpU T.hpR T.hpt hn hm hJ' had).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (T.total_price ?_ h ?_ ?_)) (Nat.cast_nonneg m)))
  · exact (total_rate hp hb T.hpL T.depth hC R f M J).trans_eq (by unfold allowance; ring)
  · unfold D
    rw [sum_add_distrib,sum_add_distrib]
    exact (add_le_add (add_le_add (total_rate hp hb T.hpL T.depth' hC R f M J)
      (total_escapes hp hb T.hpL T.depth hC R f M J))
      (total_escapes hp hb T.hpL T.depth' hC R f M J)).trans_eq
      (by unfold reserve allowance errors; ring)
  · exact (total_escapes hp hb T.hpL T.depth hC R f M J).trans_eq (by unfold errors; ring)

end Plan
end
end Astra.Free
