import Renyi.OLater

/-! # Exact resampling identities for a real prefix -/
open Finset Real Function
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} {B : ℝ} {X : Ω → ℝ} {d m N : ℕ}

def front (B : ℝ) (X : Ω → ℝ) (m : ℕ) (w : Fin N → Ω) :=
  B^m * ∑ i : Fin N, if i.val < m then B⁻¹^i.val * X (w i) else 0

def slot (B : ℝ) (X : Ω → ℝ) (m : ℕ) (w : Fin N → Ω) := ⌊front B X m w⌋

lemma front_done (B : ℝ) (X : Ω → ℝ) (w : Fin N → Ω) :
    front B X N w = B^N * series B X N w := by
  simp only [front,series,Fin.is_lt,ite_true]

lemma front_zero (B : ℝ) (X : Ω → ℝ) (w : Fin N → Ω) : front B X 0 w = 0 := by
  simp [front]

lemma front_fresh (hb : 0 < B) (X : Ω → ℝ) (j : Fin N) (w : Fin N → Ω) (y : Ω) :
    front B X (j.val+1) (update w j y) = B*front B X j.val w + B*X y := by
  let f := fun i : Fin N => if i.val < j.val then B⁻¹^i.val*X (w i) else 0
  have he (i : Fin N) :
      (if i.val < j.val+1 then B⁻¹^i.val*X (update w j y i) else 0) =
      f i + if i=j then B⁻¹^j.val*X y else 0 := by
    by_cases hi : i = j
    · subst i; simp [f]
    have hn : i.val ≠ j.val := fun h => hi (Fin.ext h)
    rw [update_of_ne hi,ite_eq_right hi,add_zero]
    simp only [f,show i.val < j.val+1 ↔ i.val < j.val by omega]
  unfold front
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  dsimp only [f]
  rw [pow_succ',inv_pow]
  field_simp

lemma front_change (hb : 0 < B) (X : Ω → ℝ) {i : Fin N} (hi : i.val+d = m)
    (hd : 0 < d) (w : Fin N → Ω) (y : Ω) :
    front B X m (update w i y) = front B X m w + B^d*(X y-X (w i)) := by
  let f := fun j : Fin N => if j.val < m then B⁻¹^j.val*X (w j) else 0
  have he (j : Fin N) :
      (if j.val < m then B⁻¹^j.val*X (update w i y j) else 0) =
      f j + if j=i then B⁻¹^i.val*(X y-X (w i)) else 0 := by
    by_cases hj : j = i
    · subst j
      simp [f,show i.val < m by omega]
      ring
    simp [f,hj]
  unfold front
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,mul_add,f]
  rw [← hi,pow_add,inv_pow]
  field_simp

lemma front_pair (hb : 0 < B) (X : Ω → ℝ) {i j : Fin N} (hi : i.val+d = j.val)
    (hd : 0 < d) (w : Fin N → Ω) (y v : Ω) :
    front B X (j.val+1) (update (update w i y) j v) =
    B*front B X j.val w + (moveOld B X d (w i) y+B*X v) := by
  rw [front_fresh hb,front_change hb X hi hd,moveOld,pow_succ']; ring

end
end Astra.Orders
