import Renyi.FLow

/-!
# Which earlier blocks disperse at an absolute time?

The schedule and the grid are fixed. The identity of a witness is a
function of the marks alone. This is essential for the resampling step.
-/
open Real Finset Function
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r : ℕ} {S : Test A β δ} {W : Window S n r M J}

structure Schedule (W : Window S n r M J) (N : ℕ) where
  v : Fin N → Fin (r+1)
  grid : Bool

namespace Schedule
variable (V : Schedule W N) (i : Fin N) (t : ℕ)

def start := origin M i.val (V.v i).val
def age := t - V.start i
def piece := W.cut (V.v i)
def prior := V.start i + M ≤ t
def lit (x : Fin N → Word α M) :=
  V.prior i t ∧ S.mark V.grid (V.age i t) ((V.piece i).read (x i))
def light (t : ℕ) (x : Fin N → Word α M) := ∃ i, V.lit i t x
def view := label β (block A β n) V.grid (V.age i t)
def renew (x : Fin N → Word α M) (y : Word α n) :=
  update x i ((V.piece i).put (x i) y)
def cond (x : Fin N → Word α M) :=
  (wordLaw A n).given (V.view i t) ((V.piece i).read (x i))

lemma resample (f : (Fin N → Word α M) → ℝ) :
    ((wordLaw A M).iid (Fin N)).E (fun x => (V.cond i t x).E
      (fun y => f (V.renew i x y))) = ((wordLaw A M).iid (Fin N)).E f :=
  (V.piece i).past_conditioned i (V.view i t) f

variable {V i t} {x : Fin N → Word α M} {y : Word α n}

lemma earlier {l : ℕ} (h : V.prior i t) (hl : t < (l+1)*M) : i.val < l := by
  by_contra! hi
  have he := Nat.mul_le_mul_right M (Nat.succ_le_succ hi)
  rw [Nat.succ_mul,Nat.succ_mul] at he
  unfold prior start origin at h
  rw [Nat.succ_mul] at hl
  omega

lemma time_eq (h : V.prior i t) : V.start i + V.age i t = t :=
  Nat.add_sub_of_le ((Nat.le_add_right ..).trans h)

lemma lit_same (hy : 0 < (V.cond i t x).w y) {s : ℕ} (hs : s ≤ t) (k : Fin N) :
    V.lit k s (V.renew i x y) = V.lit k s x := by
  by_cases hk : k = i
  · subst k
    have he : V.view i t y = V.view i t ((V.piece i).read (x i)) :=
      given_eq (full_word A n) hy
    have hh : V.age i s ≤ V.age i t := Nat.sub_le_sub_right hs _
    have ha : S.mark V.grid (V.age i s) y =
        S.mark V.grid (V.age i s) ((V.piece i).read (x i)) :=
      active_reads (P := wordLaw A n) (X := block A β n) (L := S.T.L) (η := S.T.ξ) y _
        (label_nested S.hb hh y _ he)
    simp only [lit,renew,update_self,Cut.get,ha]
  simp only [lit,renew,update_of_ne hk]

lemma light_same (hy : 0 < (V.cond i t x).w y) {s : ℕ} (hs : s ≤ t) :
    V.light s (V.renew i x y) = V.light s x :=
  congrArg Exists (funext (lit_same hy hs))

lemma light_early (V : Schedule W N) (x : Fin N → Word α M)
    (j : Fin N) (y : Word α M) {s : ℕ} (hs : s < (j.val+1)*M) :
    V.light s (update x j y) = V.light s x := by
  apply congrArg Exists
  funext i
  by_cases hp : V.prior i s
  · have hn : i ≠ j := ne_of_lt (earlier hp hs)
    simp only [lit,update_of_ne hn]
  simp only [lit,hp,false_and]

variable (V t)
def witness [Nonempty (Fin N)] (x : Fin N → Word α M) :=
  Classical.epsilon (fun i => V.lit i t x)

variable {V t} [Nonempty (Fin N)]

lemma witness_lit (h : V.light t x) : V.lit (V.witness t x) t x :=
  Classical.epsilon_spec h

lemma witness_same (hy : 0 < (V.cond i t x).w y) :
    V.witness t (V.renew i x y) = V.witness t x :=
  congrArg Classical.epsilon (funext (lit_same hy le_rfl))

end Schedule
end
end Astra.Free
