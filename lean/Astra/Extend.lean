import Astra.Mixture
import Astra.Packing

/-! # Combining independent distributions

Append a finite random translate to an existing mixture. A block
with loss ε increases the exponential moment by a factor at most z+ε.
-/
namespace Astra.Information
noncomputable section
open Finset
open scoped Classical

variable {I : Set ℝ} {z C : ℝ} {F : TestLaw} {Ω : Type*} [Fintype Ω]

def extendBy (F : TestLaw) (X w : Ω → ℝ) : TestLaw :=
  ∑ x, w x • translate (X x) F

theorem Weighted.extend (h : Weighted I z F C) (X w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    Weighted I z (extendBy F X w) ((∑ x, w x) * C) := by
  unfold extendBy
  rw [sum_mul]
  induction (univ : Finset Ω) using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact .add (.scale (hw x) (h.shift _)) ih

theorem Weighted.extend_pair (h : Weighted I z F C) (X : Ω → ℝ)
    {w : Ω → ℝ} (hp : Paired (fun x y => |X x - X y| ∈ I) w) :
    Weighted I z (extendBy F X w) ((∑ x, w x) * (C * z)) := by
  induction hp with
  | zero => simpa [extendBy] using (Weighted.zero (I := I) (z := z))
  | @add w _ x y hxy a ha ih =>
    have he : extendBy F X (fun t => w t + (if t = x then a else 0) +
        (if t = y then a else 0)) =
        extendBy F X w + (2*a) • fair (X x) (X y) F := by
      unfold extendBy
      simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq',
        mem_univ, ite_true]
      ext f
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fair]
      ring
    rw [he, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [show (∑ x, w x) + a + a = (∑ x, w x) + 2*a by ring, add_mul]
    exact .add ih (.scale (by positivity) (h.step hxy))

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1) (lam : ℝ)

/-- Action of the length-n prefix on arbitrary tests. -/
def prefixLaw (n : ℕ) : TestLaw :=
  fun f => (coin n p hp hp').mean (fun x => f (value n lam x))

theorem prefix_append (n m : ℕ) :
    prefixLaw hp hp' lam (n+m) = extendBy (prefixLaw hp hp' lam n)
      (fun y => lam^n * value m lam y) (coin m p hp hp').wt := by
  ext f
  have he (x : Fin n → Bool) (y : Fin m → Bool) :
      value (n+m) lam (Fin.append x y) = value n lam x + lam^n * value m lam y := by
    unfold value digits
    rw [Fin.sum_univ_add,mul_sum]
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,pow_add,mul_assoc]
  have hw (x : Fin n → Bool) (y : Fin m → Bool) :
      (coin (n+m) p hp hp').wt (Fin.append x y) =
        (coin n p hp hp').wt x * (coin m p hp hp').wt y := by
    unfold Tensor.Law.wt
    rw [Fin.prod_univ_add]
    simp [coin]
  unfold prefixLaw Tensor.Law.mean extendBy
  rw [← (Fin.appendEquiv (α := Bool) n m).sum_comp, Fintype.sum_prod_type, sum_comm]
  rw [Finset.sum_apply]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, he, hw, Pi.smul_apply,
    smul_eq_mul, translate, mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem Weighted.append {n : ℕ} (h : Weighted I z (prefixLaw hp hp' lam n) C) (m : ℕ) :
    Weighted I z (prefixLaw hp hp' lam (n+m)) C := by
  rw [prefix_append]
  have he := h.extend (fun y => lam^n * value m lam y) _ (coin m p hp hp').wt_nonneg
  rwa [Tensor.Law.mass_one,one_mul] at he

theorem Weighted.placed {n m : ℕ} (h : Weighted I z (prefixLaw hp hp' lam n) C)
    (hl : 0 < lam) (hz : 0 ≤ z) {ε : ℝ} (r : (Fin m → Bool) → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hloss : ∑ x, r x ≤ ε)
    (hpairs : Paired (fun x y => lam^n * |value m lam x - value m lam y| ∈ I)
      ((coin m p hp hp').wt - r)) :
    ∃ C', C' ≤ C * (z + ε) ∧ Weighted I z (prefixLaw hp hp' lam (n+m)) C' := by
  let X := fun x => lam^n * value m lam x
  let w := (coin m p hp hp').wt
  have he := h.extend_pair X (w := w - r) (hpairs.mono (by
    intro x y hxy
    simpa only [X,← mul_sub, abs_mul, abs_of_pos (pow_pos hl n)] using hxy))
  have he' := he.add (h.extend X r hr)
  have hid : extendBy (prefixLaw hp hp' lam n) X (w-r) +
      extendBy (prefixLaw hp hp' lam n) X r = extendBy (prefixLaw hp hp' lam n) X w := by
    simp [extendBy,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [hid] at he'
  rw [prefix_append]
  refine ⟨_,?_,he'⟩
  have hC := (h.basic hz).2
  have hW : ∑ x, w x = 1 := Tensor.Law.mass_one _
  simp only [Pi.sub_apply,sum_sub_distrib,hW]
  linarith only [mul_le_mul_of_nonneg_left hloss hC,
    mul_nonneg (sum_nonneg (s := univ) (fun x _ => hr x)) (mul_nonneg hC hz)]

end
end Astra.Information
#print axioms Astra.Information.Weighted.placed
