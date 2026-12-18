import Many.Rate
import Overlap.Full

open MeasureTheory Filter Topology Real Finset
open scoped Classical ENNReal
namespace Astra.Many
open Information
open Overlap (observed excluded_budget volume_affine)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

def leftPart (m n : ℕ) (x : Word α (m+n)) : Word α m :=
  ((Fin.appendEquiv (α := α) m n).symm x).1

omit [Fintype α] in
@[simp] lemma left_append {m n : ℕ} (u : Word α m) (v : Word α n) :
    leftPart m n (Fin.append u v) = u :=
  congrArg Prod.fst ((Fin.appendEquiv (α := α) m n).symm_apply_apply (u,v))

lemma posterior_append (hl : 0 < lam) {m n : ℕ} (u : Word α m) (v : Word α n) :
    post (letters A (m+n)).wt (val A (m+n) lam) (leftPart m n) (Fin.append u v) u =
      (letters A m).wt u * prob A lam n v /
        prob A lam (m+n) (Fin.append u v) := by
  unfold post
  congr 1
  rw [← (Fin.appendEquiv (α := α) m n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_wt,append_value]
  rw [sum_eq_single u]
  · unfold prob mass
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp [mul_eq_mul_left_iff,(pow_pos hl m).ne',mul_ite]
  · intro b _ h
    simp [h]
  · simp

def test (lam : ℝ) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) (u : Word α m) :=
  (letters A m).wt u * (g ((x - val A m lam u)/lam^m) / g x) / lam^m

def cost (lam : ℝ) {m : ℕ} (u v : Word α m) (g : ℝ → ℝ) (x : ℝ) :=
  (∑ i, test A lam m g x i) - min (test A lam m g x u) (test A lam m g x v)

def extend (lam : ℝ) (n : ℕ) (t : ℝ) (x : Word α n) :=
  val A n lam x + lam^n * t

lemma extend_append (lam : ℝ) {m n : ℕ} (t : ℝ) (u : Word α m) (v : Word α n) :
    extend A lam (m+n) t (Fin.append u v) = val A m lam u + lam^m * extend A lam n t v := by
  unfold extend
  rw [append_value,pow_add]
  ring

def meanAt (lam : ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ) :=
  ∑ x, (letters A n).wt x * F (extend A lam n t x)

private lemma pointwise (hl : 0 < lam) {m n : ℕ} (u : Word α m) (v : Word α n)
    (t : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) :
    1 - log (lam^m) + (-log (prob A lam n v) + log (g (extend A lam n t v))) ≤
      -log (prob A lam (m+n) (Fin.append u v)) + log (g (extend A lam (m+n) t (Fin.append u v))) +
      test A lam m g (extend A lam (m+n) t (Fin.append u v)) u /
        post (letters A (m+n)).wt (val A (m+n) lam) (leftPart m n) (Fin.append u v) u := by
  rw [posterior_append A hl,test,extend_append,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_pos hl m).ne']
  let X := val A m lam u + lam^m * extend A lam n t v
  let Y := extend A lam n t v
  have h := positive A m u
  have hN := prob_pos A lam (m+n) (Fin.append u v)
  have hn := prob_pos A lam n v
  have h1 := hg X
  have h2 := hg Y
  have hL := log_le_sub_one_of_pos (by positivity :
      0 < (letters A m).wt u * (g Y / g X) / lam^m /
        ((letters A m).wt u * prob A lam n v / prob A lam (m+n) (Fin.append u v)))
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul h.ne' (by positivity),log_div h2.ne' h1.ne',log_div (by positivity) hN.ne',
    log_mul h.ne' hn.ne'] at hL
  unfold X Y at hL
  linarith only [hL]

/-- A deterministic inequality for every common infinite tail t. -/
theorem finite_gain (hl : 0 < lam) {m : ℕ} (u v : Word α m)
    (n : ℕ) (he : ∀ x y : Word α n,
      val A m lam u + lam^m * val A n lam x ≠ val A m lam v + lam^m * val A n lam y)
    (t : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) :
    1 - log (lam^m) + (entropy A lam n + meanAt A lam n t (fun x => log (g x))) ≤
      entropy A lam (m+n) + meanAt A lam (m+n) t (fun x => log (g x)) +
        meanAt A lam (m+n) t (cost A lam u v g) := by
  let N := m+n
  let L := letters A N
  let R (x : Word α N) := test A lam m g (extend A lam N t x)
  have hdis (x y : Word α (m+n)) (hx : leftPart m n x = u) (hy : leftPart m n y = v) :
      val A (m+n) lam x ≠ val A (m+n) lam y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv (α := α) m n).surjective x
    obtain ⟨⟨k,l⟩,rfl⟩ := (Fin.appendEquiv (α := α) m n).surjective y
    simp only [Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_value] at *
    subst i k
    exact he j l
  have hpos (x) (i) : 0 ≤ R x i := by
    unfold R test
    exact div_nonneg (mul_nonneg (positive ..).le (div_nonneg (hg _).le (hg _).le))
      (pow_pos hl _).le
  have hc (x y : Word α N) (h : val A N lam x = val A N lam y) : R x = R y := by
    unfold R extend
    rw [h]
  have hb := excluded_budget (positive A _ ) u v hdis R hpos hc
  refine le_trans ?_ (add_le_add le_rfl hb)
  unfold entropy observed meanAt
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← (Fin.appendEquiv (α := α) m n).sum_comp,Fintype.sum_prod_type]
  let f (x : Word α n) := -log (prob A lam n x) + log (g (extend A lam n t x))
  have hid :
      1 - log (lam^m) + ∑ x, (letters A n).wt x * f x =
        ∑ i, ∑ x, ((letters A m).wt i * (letters A n).wt x) * (1-log (lam^m)+f x) := by
    simp only [mul_assoc,mul_add,sum_add_distrib,← mul_sum,← sum_mul,
      Tensor.Law.mass_one,one_mul]
  simp only [← mul_add, Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_wt]
  unfold f prob at hid
  rw [hid]
  exact sum_le_sum fun i _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (pointwise A hl i x t g hg) (mul_nonneg (positive ..).le (positive ..).le)

end
end Astra.Many
#print axioms Astra.Many.finite_gain
