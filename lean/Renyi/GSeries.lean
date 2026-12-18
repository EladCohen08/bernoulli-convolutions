import Renyi.GContract

/-! # Spreading in independent columns -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω : Type} [Fintype Ω] {K : ℕ} {P : Law Ω} {d : Ω → ℝ} {b : ℝ}

def seriesVal {I : Type} (d : I → ℝ) (l : ℝ) (n : ℕ) (x : Fin n → I) :=
  ∑ i, l^i.val*d (x i)

def integerVal (K : ℕ) (l : ℝ) := seriesVal (fun i : Fin K => (i.val : ℝ)) l

lemma series_cons {I : Type} (d : I → ℝ) (l : ℝ) (n : ℕ) (x : I) (y : Fin n → I) :
    seriesVal d l (n+1) (Fin.cons x y) = d x + l * seriesVal d l n y := by
  simp only [seriesVal,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,mul_sum]

lemma integer_sum (K n : ℕ) (l z : ℝ) (f : ℝ → ℝ) :
    ∑ w, f (z + integerVal K l (n+1) w) =
      ∑ j : Fin K, ∑ w, f (z+(j.val + l*integerVal K l n w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin K)).sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun w _ => by
    simp only [integerVal, Fin.consEquiv,Equiv.coe_fn_mk,series_cons]

lemma series_mean (P : Law Ω) (d : Ω → ℝ) (n : ℕ) (l : ℝ) (f : ℝ → ℝ) :
    (P.iid (Fin (n+1))).E (fun w => f (seriesVal d l (n+1) w)) =
    P.E (fun i => (P.iid (Fin n)).E (fun w => f (d i+l*seriesVal d l n w))) := by
  unfold Law.E
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,Law.iid_w,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,series_cons,mul_sum,mul_assoc]

lemma Pack.tensor (h : Pack P d K b) (hb : 0 ≤ b) (n : ℕ) (l : ℝ)
    (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ f v) (D : ℝ) (hD : 0 ≤ D)
    (hu : ∀ z : ℝ, ∑ j, f (z+integerVal K l n j) ≤ D) :
    (P.iid (Fin n)).E (fun x => f (seriesVal d l n x)) ≤ b^n*D := by
  induction n generalizing f with
  | zero => simpa [seriesVal,integerVal] using hu 0
  | succ n ih =>
    rw [series_mean,pow_succ',mul_assoc]
    apply h (fun v => (P.iid (Fin n)).E fun x => f (v+l*seriesVal d l n x))
      (fun v => Law.nonneg _ fun x => hf _) _ (by positivity)
    intro z
    rw [← Law.sumE _ _ (fun j : Fin K => fun x =>
      f (z+j.val+l*seriesVal d l n x))]
    apply ih (fun v => ∑ j : Fin K, f (z+j.val+l*v)) (fun _ => sum_nonneg fun _ _ => hf _)
    intro u
    rw [sum_comm]
    refine le_trans ?_ (hu (z+l*u))
    rw [integer_sum]
    exact le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun w _ =>
      congrArg f (by ring))

end
end Astra.Resolution
