import Renyi.CJoin
import Renyi.CPowers

/-! # The entropy cost of omitting the end of each period -/
open Real MeasureTheory Filter Finset
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet Word letters val)
open Orders (Grouping)
open Renyi (H h)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : Alphabet α} {l : ℝ} {m n : ℕ}

def combine (B : Grouping A l m) (C : Grouping A l n) (D : Grouping A l (m+n)) :
    Join B.A C.A D.A (B.b/D.b) (l^m*C.b/D.b) where
  e := Fin.appendEquiv m n
  c := (B.c + l^m*C.c - D.c)/D.b
  wt x y := by
    rw [D.weights,B.weights,C.weights,Orders.bundle_weight,Orders.bundle_weight,Orders.bundle_weight]
    exact Many.append_wt A x y
  d x y := by
    change D.A.d (Fin.append x y) = _
    have he := Many.append_value A l x y
    rw [D.digits,B.digits,C.digits] at he
    have hp := D.pos
    field_simp
    linarith only [he]

lemma joined_bound (B : Grouping A l m) (C : Grouping A l n)
    (D : Grouping A l (m+m)) (E : Grouping A l (m+m+n))
    (hp : 0 < m) (q : ℝ) (hq : 1 < q) :
    ((m+m+n:ℕ):ℝ) * h A l q ≤
      2*h B.A (l^(m+m+n)) q + h C.A (l^(m+m+n)) q := by
  rw [← Orders.grouped_h E (by omega) hq,two_mul]
  exact ((combine D C E).rate _ hq).trans (add_le_add_left ((combine B B D).rate _ hq) _)

end
end Astra.Regularity
