import Renyi.SqDelete
import Renyi.Rate

/-! # Small pairs of finite sums

The actual product law on two words is used throughout. No distinctness
of words or letters is assumed.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
open Many (Alphabet Word val letters)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α)

def wordLaw (n : ℕ) := (single A).iid (Fin n)
def pairLaw (n : ℕ) := (wordLaw A n).prod (wordLaw A n)
def difVal (l : ℝ) (n : ℕ) (w : Word α n × Word α n) :=
  val A n l w.1 - val A n l w.2
def collision (l : ℝ) (n : ℕ) (r : ℝ) :=
  (pairLaw A n).pr (fun w => |difVal A l n w| ≤ r)

def zipPairs (α : Type) (n : ℕ) : (Word α n × Word α n) ≃ (Fin n → α × α) where
  toFun w i := (w.1 i,w.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma zip_phase (β : ℝ) (Q n : ℕ) (w : Word α n × Word α n) :
    series β (phase A Q) n (zipPairs α n w) = angle Q * difVal A β⁻¹ n w := by
  simp only [series,phase,difVal,Many.val,Many.term,zipPairs,Equiv.coe_fn_mk,
    ← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma zip_pr (β : ℝ) (Q n : ℕ) (f : ℝ → Prop) :
    ((twin A).iid (Fin n)).pr (fun x => f (series β (phase A Q) n x)) =
    (pairLaw A n).pr (fun w => f (angle Q * difVal A β⁻¹ n w)) := by
  unfold Law.pr Law.E
  rw [← (zipPairs α n).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  simp only [zip_phase]
  simp only [twin,Law.iid_w,Law.prod,zipPairs,Equiv.coe_fn_mk,prod_mul_distrib,
    pairLaw,wordLaw]

lemma collision_mono (l : ℝ) (n : ℕ) : Monotone (collision A l n) := by
  intro r s h
  exact Law.mono _ fun _ => flag_mono fun e => e.trans h

lemma exact_collision (l : ℝ) (n : ℕ) :
    collision A l n 0 = Renyi.Z A l 2 n := by
  have he (x : Word α n) :
      (wordLaw A n).E (fun y => flag (|difVal A l n (x,y)| ≤ 0)) =
      Renyi.weight A l n (val A n l x) := by
    unfold Law.E Renyi.weight Renyi.fiberMass
    apply sum_congr rfl
    intro y _
    have hw : (wordLaw A n).w y = (letters A n).wt y := rfl
    rw [hw]
    simp only [difVal,abs_nonpos_iff,sub_eq_zero,flag]
    by_cases he : Many.val A n l x = Many.val A n l y
    · simp [he]
    simp [he,Ne.symm he]
  have hz : Renyi.Z A l 2 n =
      (wordLaw A n).E (fun x => Renyi.weight A l n (val A n l x)) := by
    unfold Renyi.Z
    simp_rw [rpow_two,sq]
    exact Renyi.grouped A l n _
  rw [collision,Law.pr,pairLaw,Law.prod_E,hz]
  exact Law.cong _ he

lemma collision_grid {β : ℝ} {Q : ℕ} (hq : Period β Q) (n : ℕ) (h0 : 0 < β) :
    collision A β⁻¹ n (1/(β^n*angle Q)) =
      ((twin A).iid (Fin n)).pr (fun x => β^n*|series β (phase A Q) n x| ≤ 1) := by
  rw [zip_pr A β Q n (fun d => β^n*|d| ≤ 1)]
  have hp := angle_pos hq.pos
  apply Law.cong
  intro x
  simp only [abs_mul,abs_of_pos hp,← mul_assoc,le_div_iff₀' (by positivity : 0 < β^n*angle Q)]

end
end Astra.Square
