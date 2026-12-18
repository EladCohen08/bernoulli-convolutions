import Renyi.NMix
import Renyi.MReference

/-! # Comparing a dependent source with independent long blocks -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l D : ℝ} {m : ℕ}
    (U : Path T l α) {P : Measure Ω} [IsProbabilityMeasure P]

lemma Code.cut_average (C : Code T) (ht : Measurable T) (hd : C.Decoupled P m D)
    (n : ℕ) (g : ℝ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∫ x, g (C.read (m+n) x) ∂P) ≤ D *
      ∫ x, (∫ y, g (C.merge m (C.read m x) (C.read n y)) ∂P) ∂P := by
  let J := (C.table m).joint (C.after ht m n)
  let F := fun u : ℝ × ℝ => g (C.merge m u.1 u.2)
  have he : (fun x => g (C.read (m+n) x)) = fun x => F (J.read x) :=
    funext fun x => congrArg g (C.append m n x)
  rw [he,J.expected P F,C.expectation P m (fun z => ∫ y, g (C.merge m z (C.read n y)) ∂P)]
  change (∑ u ∈ C.pool m ×ˢ C.pool n, J.mass P u * F u) ≤ _
  rw [sum_product,mul_sum]
  apply sum_le_sum
  intro z _
  rw [C.expectation P n (fun w => g (C.merge m z w)),mul_sum,mul_sum]
  apply sum_le_sum
  intro w _
  have h : J.mass P (z,w) ≤ D*(C.mass P m z * C.mass P n w) := by
    simp only [Table.mass,J,Table.joint,table,after,Function.comp_apply,Prod.mk.injEq]
    exact hd n z w
  exact (mul_le_mul_of_nonneg_right h (hg _)).trans_eq (by simp only; ring)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma first_sum (R : Law α) (v : α → ℝ) (r : ℝ) (k : ℕ) (g : ℝ → ℝ) :
    (R.iid (Fin (1+k))).E (fun w => g (∑ i, r^i.val*v (w i))) =
      R.E (fun x => (R.iid (Fin k)).E fun w => g (v x+r*(∑ i, r^i.val*v (w i)))) := by
  rw [← R.marginal (0:Fin 1)]
  unfold Law.E
  rw [← (Fin.appendEquiv (α := α) 1 k).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Law.iid_w,Fin.sum_univ_add,
    Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,
    Fin.sum_univ_one,Fin.val_zero,Fin.prod_univ_one,pow_zero,one_mul,pow_add,pow_one,
    mul_sum,mul_assoc]

namespace Path
variable {R : Law (Word α m)}

lemma first_compare (hr : ∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z)
    (g : ℝ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∫ x, g (U.code.read m x) ∂P) ≤ 2 * R.E (fun x => g (val U.A m l x)) := by
  rw [U.code.expectation,← hist_sum R (val U.A m l) g,mul_sum]
  change (∑ z ∈ univ.image (val U.A m l), U.code.mass P m z*g z) ≤ _
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr z) (hg z)

lemma iid_compare (hD : 0 < D) (hd : U.code.Decoupled P m D)
    (hr : ∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z) (k : ℕ)
    (g : ℝ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∫ x, g (U.code.read (m*k) x) ∂P) ≤
      (2*D)^k * (R.iid (Fin k)).E (fun w => g (∑ i, (l^m)^i.val * val U.A m l (w i))) := by
  induction k generalizing g with
  | zero =>
    have he (x) : U.code.read 0 x = 0 := by
      change Many.partialSum U.A l 0 (U.symbols x) = _
      simp [Many.partialSum]
    simp [he]
  | succ k ih =>
    let F (z : ℝ) := (R.iid (Fin k)).E fun w =>
      g (z + l^m*(∑ i, (l^m)^i.val * val U.A m l (w i)))
    have hn (z) : 0 ≤ F z := Law.nonneg _ fun _ => hg _
    rw [add_comm k 1,Nat.mul_add,Nat.mul_one]
    refine (U.code.cut_average U.mt hd (m*k) g hg).trans ?_
    have he (z) : (∫ y, g (U.code.merge m z (U.code.read (m*k) y)) ∂P) ≤
        (2*D)^k * F z := ih (fun a => g (z+l^m*a)) (fun _ => hg _)
    refine (mul_le_mul_of_nonneg_left (integral_mono
      (U.code.integrable_read P m (fun z => ∫ y, g (U.code.merge m z (U.code.read (m*k) y)) ∂P))
      (U.code.integrable_read P m (fun z => (2*D)^k * F z))
      (fun x => he _)) hD.le).trans ?_
    rw [integral_const_mul,first_sum]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (U.first_compare hr F hn) (by positivity)) hD.le).trans_eq ?_
    change _ = (2*D)^(1+k) * R.E (fun x => F (val U.A m l x))
    rw [pow_add,pow_one]
    ring

end Path
end
end Astra.Stationary
