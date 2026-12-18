import Renyi.GPeak

/-! # A finite block minorizes a uniform integer alphabet -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {K : ℕ}

def column (d : Ω → ℝ) (m : ℕ) (x : Fin m → Ω) := ∑ i, d (x i)

lemma column_add (P : Law Ω) (d : Ω → ℝ) (m n : ℕ) (f : ℝ → ℝ) :
    (P.iid (Fin (m+n))).E (fun x => f (column d (m+n) x)) =
    (P.iid (Fin m)).E (fun x => (P.iid (Fin n)).E (fun y =>
      f (column d m x + column d n y))) := by
  unfold Law.E
  rw [← (Fin.appendEquiv (α := Ω) m n).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Law.iid_w,column,Fin.sum_univ_add,
    Fin.prod_univ_add,Fin.append_left,Fin.append_right,mul_sum,mul_assoc]

def Minorant (P : Law Ω) (d : Ω → ℝ) (K : ℕ) (a : ℝ) :=
  ∀ f : ℝ → ℝ, (∀ v, 0 ≤ f v) → a * ∑ j : Fin K, f j.val ≤ P.E fun x => f (d x)

lemma minorant (P : Law Ω) (hp : P.Full) (d : Ω → ℝ)
    (h0 : ∃ u, d u = 0) (h1 : ∃ v, d v = 1) (hK : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ a*K ≤ 1 ∧ Minorant (P.iid (Fin K)) (column d K) K a := by
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := h1
  let b (j : Fin K) := fun i : Fin K => if i < j then v else u
  have hb (j : Fin K) : column d K (b j) = j.val := by
    simp only [column,b,apply_ite d,hv,hu,← sum_filter]
    have hf : univ.filter (fun i => i < j) = Iio j := by ext i; simp
    simp [hf,Fin.card_Iio]
  have hi : Function.Injective b := by
    intro j k h
    have e := (hb j).symm.trans ((congrArg (column d K) h).trans (hb k))
    exact Fin.ext (Nat.cast_injective (R := ℝ) e)
  let Q := P.iid (Fin K)
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => Q.w (b j))
    (show (@univ (Fin K) _).Nonempty from ⟨⟨0,hK⟩,mem_univ _⟩)
  have ha : Minorant Q (column d K) K (Q.w (b j)) := by
    intro f hf
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := univ.image b)
      (subset_univ _) (fun x _ _ => mul_nonneg (Q.pos x) (hf (column d K x))))
    rw [sum_image hi.injOn]
    refine sum_le_sum fun k hk => ?_
    simp only [hb]
    exact mul_le_mul_of_nonneg_right (hj k hk) (hf _)
  refine ⟨Q.w (b j),P.iid_full hp _,?_,ha⟩
  simpa using ha (fun _ => 1) (fun _ => zero_le_one)

end
end Astra.Resolution
