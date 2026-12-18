import Renyi.GAffinity

/-! # Repeated shifts with a prescribed atom bound -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {q b t p : ℝ} {m : ℕ}
    {P : Law Ω} {X : Ω → ℤ} {Q : Law Γ} {Y : Γ → ℤ}

/-- A peak bound for the sum of m independent observations. -/
def Peak (P : Law Ω) (X : Ω → ℤ) (m : ℕ) (p : ℝ) :=
  ∀ z, hist (P.iid (Fin m)) (addUp X m) z ≤ p

lemma iid_sub (P : Law Ω) (X : Ω → ℤ) (m : ℕ) (f : ℤ → ℝ) :
    ((P.prod P).iid (Fin m)).E (fun x => f (addUp (delta X) m x)) =
    (P.iid (Fin m)).E (fun x => (P.iid (Fin m)).E (fun y => f (addUp X m y - addUp X m x))) := by
  let e : ((Fin m → Ω) × (Fin m → Ω)) ≃ (Fin m → Ω × Ω) :=
    ⟨fun a i => (a.1 i,a.2 i),fun x => (fun i => (x i).1,fun i => (x i).2),
      fun x => by rfl,fun x => by rfl⟩
  unfold Law.E
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [Law.iid_w,e,Equiv.coe_fn_mk,addUp,delta,sum_sub_distrib,Law.prod,
    prod_mul_distrib,mul_sum,mul_assoc]

lemma Peak.delta (h : Peak P X m p) : Peak (P.prod P) (Orders.delta X) m p := by
  intro z
  rw [hist,Law.pr,iid_sub P X m (fun y => flag (y=z))]
  exact Law.le _ fun x => (Law.mono _ (g := fun y => flag (addUp X m y = z+addUp X m x))
    (fun y => flag_mono fun e => sub_eq_iff_eq_add.mp e)).trans (h _)

lemma Peak.shift (h : Peak P X m p) (Q : Law Γ) (Y : Γ → ℤ) (z : ℤ) :
    hist (Q.prod (P.iid (Fin m))) (travel X Y) z ≤ p := by
  rw [hist,Law.pr,Law.prod_E]
  apply Q.le
  intro x
  refine (Law.mono _ (g := fun y => flag (addUp X m y = z-Y x)) ?_).trans (h _)
  exact fun y => flag_mono fun e => eq_sub_iff_add_eq'.mpr e

theorem Peak.survival (h : Peak P X m p) (Q : Law Γ) (Y : Γ → ℤ)
    (hq : 1 < q) (ht : 0 < t) :
    recur P X (radicand Q Y q) (univ.image Y) m ≤
      √(en Q Y q) * (√(t^(q-1)) + √(p/t)*√(en Q Y q)) := by
  have hh := rad_window Q Y hq
  have he := en_pos Q Y q
  refine (tilted_bound hh he).trans ?_
  simp_rw [rad_sq]
  exact mul_le_mul_of_nonneg_left (aff_total Q Y _ _ hq ht (h.shift _ _)) (sqrt_nonneg _)

end
end Astra.Resolution
