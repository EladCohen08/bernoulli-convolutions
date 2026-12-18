import Renyi.GColumn

/-! # Packing a sum of independent copies -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {K m : ℕ}
  {P : Law Ω} {d : Ω → ℝ} {a b D : ℝ} {f : ℝ → ℝ}

def Pack (P : Law Ω) (d : Ω → ℝ) (K : ℕ) (b : ℝ) :=
  ∀ f : ℝ → ℝ, (∀ v, 0 ≤ f v) → ∀ D : ℝ, 0 ≤ D →
    (∀ z : ℝ, ∑ j : Fin K, f (z+j.val) ≤ D) → (P.E fun x => f (d x)) ≤ b*D

lemma Pack.translate (h : Pack P d K b) (hf : ∀ v, 0 ≤ f v)
    (hD : 0 ≤ D) (hu : ∀ z : ℝ, ∑ j : Fin K, f (z+j.val) ≤ D) (v : ℝ) :
    P.E (fun x => f (v+d x)) ≤ b*D := by
  apply h _ (fun _ => hf _) _ hD
  intro z
  simpa only [add_assoc] using hu (v+z)

lemma Pack.extend (h : Pack (P.iid (Fin m)) (column d m) K b) (n : ℕ) :
    Pack (P.iid (Fin (n+m))) (column d (n+m)) K b := by
  intro f hf D hD hu
  rw [column_add]
  exact Law.le _ fun x => h.translate hf hD hu _

lemma Minorant.contract {Q : Law Γ} {e : Γ → ℝ}
    (hm : Minorant Q e K a) (ha : 0 ≤ a) (h : Pack P d K b)
    (hf : ∀ v, 0 ≤ f v) (hD : 0 ≤ D) (hu : ∀ z : ℝ, ∑ j : Fin K, f (z+j.val) ≤ D) :
    Q.E (fun y => P.E (fun x => f (e y + d x))) ≤ (a+(1-a*K)*b)*D := by
  let g (v : ℝ) := P.E (fun x => f (v+d x))
  have hg : ∑ j : Fin K, g j.val ≤ D := by
    unfold g
    rw [← P.sumE univ (fun (j : Fin K) x => f (j.val+d x))]
    apply P.le
    intro x
    simpa only [add_comm (d x)] using hu (d x)
  have hh := hm (fun v => b*D-g v)
    (fun v => sub_nonneg.mpr (h.translate hf hD hu v))
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Q.sub (fun _ => b*D) (fun y => g (e y)), Q.const] at hh
  change Q.E (fun y => g (e y)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hg ha]

lemma pack_one (P : Law Ω) (d : Ω → ℝ) (hK : 0 < K) :
    Pack P d K 1 := by
  intro f hf D _ hu
  rw [one_mul]
  apply P.le
  intro x
  refine le_trans ?_ (hu (d x))
  simpa using single_le_sum (f := fun j : Fin K => f (d x+j.val))
    (fun j _ => hf _) (mem_univ (⟨0,hK⟩ : Fin K))

lemma pack_many (hK : 0 < K) (ha : 0 < a)
    (hm : Minorant (P.iid (Fin K)) (column d K) K a) (n : ℕ) :
    Pack (P.iid (Fin (K*n))) (column d (K*n)) K ((K:ℝ)⁻¹+(1-a*K)^n) := by
  induction n with
  | zero =>
    intro f hf D hD hu
    have h := pack_one (P.iid (Fin (K*0))) (column d (K*0)) hK f hf D hD hu
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hD)
    rw [pow_zero]
    exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    intro f hf D hD hu
    rw [column_add]
    refine (hm.contract ha.le ih hf hD hu).trans_eq ?_
    have hz : (K : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring

end
end Astra.Resolution
