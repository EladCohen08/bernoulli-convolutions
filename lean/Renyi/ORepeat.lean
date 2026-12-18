import Renyi.OCauchy

/-! # Doubling the number of independent differences -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) (Z : Ω → ℤ) {H : ℤ → ℝ} {s : Finset ℤ}
variable {b : ℝ}

def symmetric (P : Law Ω) (Z : Ω → ℤ) := ∀ f : ℤ → ℝ, P.E (fun x => f (-Z x)) =
  P.E (fun x => f (Z x))
def addUp (Z : Ω → ℤ) (m : ℕ) (x : Fin m → Ω) := ∑ i, Z (x i)
def recur (H : ℤ → ℝ) (s : Finset ℤ) (m : ℕ) := covar (P.iid (Fin m)) (addUp Z m) H s

lemma delta_sym : symmetric (P.prod P) (delta Z) := by
  intro f
  rw [Law.prod_E,Law.prod_E,Law.swap]
  simp only [delta,neg_sub]

lemma one_copy (f : ℤ → ℝ) :
    (P.iid (Fin 1)).E (fun x => f (addUp Z 1 x)) = P.E (fun x => f (Z x)) := by
  simp only [addUp,Fin.sum_univ_one]
  exact P.marginal (0 : Fin 1) (fun x => f (Z x))

lemma concat (m n : ℕ) (f : ℤ → ℝ) :
    (P.iid (Fin (m+n))).E (fun x => f (addUp Z (m+n) x)) =
    (P.iid (Fin m)).E (fun x => (P.iid (Fin n)).E (fun y =>
      f (addUp Z m x + addUp Z n y))) := by
  unfold Law.E
  rw [← (Fin.appendEquiv (α := Ω) m n).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Law.iid_w,addUp,Fin.sum_univ_add,
    Fin.prod_univ_add,Fin.append_left,Fin.append_right,mul_sum,mul_assoc]

lemma repeat_sym (hs : symmetric P Z) (m : ℕ) : symmetric (P.iid (Fin m)) (addUp Z m) := by
  induction m with
  | zero => intro f; simp [addUp]
  | succ m ih =>
    intro f
    rw [concat P Z m 1 (fun v => f (-v)),concat]
    apply Eq.trans _ (ih (fun v => (P.iid (Fin 1)).E fun y => f (v + addUp Z 1 y)))
    apply Law.cong
    intro x
    rw [one_copy P Z (fun v => f (-(addUp Z m x + v))),one_copy P Z (fun v =>
      f (-addUp Z m x+v))]
    simpa only [neg_add] using hs (fun v => f (-addUp Z m x+v))

lemma recur_one : recur P Z H s 1 = covar P Z H s := by
  refine sum_congr rfl fun i _ => congrArg _ (one_copy P Z (fun v => H (i-v)))

lemma recur_double (hs : symmetric P Z) (m : ℕ) :
    covar ((P.iid (Fin m)).prod (P.iid (Fin m))) (delta (addUp Z m)) H s =
    recur P Z H s (m+m) := by
  refine sum_congr rfl fun i _ => congrArg (H i * ·) ?_
  unfold blur
  rw [Law.prod_E,concat P Z m m (fun v => H (i-v))]
  apply Eq.trans _ (repeat_sym P Z hs m (fun v => (P.iid (Fin m)).E fun y =>
    H (i-(v+addUp Z m y))))
  simp only [delta,sub_eq_neg_add]

theorem Window.iteration (h : Window H s b) (hb : 0 < b) (hs : symmetric P Z)
    {x : ℝ} (r : ℕ) (hc : recur P Z H s (2^r) ≤ b * exp x) :
    covar P Z H s ≤ b * exp (x/2^r) := by
  induction r generalizing x with
  | zero => simpa only [pow_zero,recur_one,div_one] using hc
  | succ r ih =>
    rw [pow_succ,mul_two] at hc
    have hu := h.square (P.iid (Fin (2^r))) (addUp Z (2^r))
    rw [recur_double P Z hs] at hu
    have hh : recur P Z H s (2^r) ≤ b * exp (x/2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq (exp _),← exp_add,add_halves,sq b,mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left hc hb.le)
    refine (ih hh).trans_eq ?_
    rw [pow_succ]
    congr 2
    ring

end
end Astra.Orders
