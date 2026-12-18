import Renyi.WOrders
import Renyi.LBlock
import Renyi.SqSign
import Renyi.LGrouping
import Renyi.OHighest

/-! # Prefix differences and collision rates ignore the sign of the contraction -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}

def Diff (A : Alphabet α) (l : ℝ) (n : ℕ) (t : ℝ) :=
  ∃ w : Word α n × Word α n, difVal A l n w = t

lemma swap (A : Alphabet α) (l : ℝ) (n : ℕ) (w : Word α n × Word α n) :
    difVal A (-l) n (paritySwap α n w) = difVal A l n w := by
  simp only [difVal,Many.val,Many.term,← sum_sub_distrib,paritySwap,Equiv.coe_fn_mk]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h
    rw [h.neg_pow]
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_pow]
    ring

lemma diff_abs : Diff A |l| n t ↔ Diff A l n t := by
  rcases le_total 0 l with hl|hl
  · rw [abs_of_nonneg hl]
  rw [abs_of_nonpos hl]
  unfold Diff
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := (paritySwap α n).surjective w
    exact ⟨v,(swap A l n v).symm⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,swap A l n w⟩

lemma collision_rate_abs (A : Alphabet α) (l : ℝ) :
    Renyi.h A |l| 2 = Renyi.h A l 2 := by
  rcases le_total 0 l with hl|hl
  · rw [abs_of_nonneg hl]
  rw [abs_of_nonpos hl]
  simp_rw [Renyi.h,Renyi.H,← exact_collision,collision_neg]

variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

lemma ungrouped_range (C : Grouping A l m) (x : Word α (m*n)) :
    ∃ y : Word (Word α m) n, val A (m*n) l x = offset C n + C.b*val C.A n (l^m) y := by
  let z := val A (m*n) l x
  have h := grouped_expectation C n (fun t => flag (t = z))
  by_contra! hh
  have he : (wordLaw C.A n).E (fun y => flag (offset C n + C.b*val C.A n (l^m) y = z)) = 0 := by
    refine ((wordLaw C.A _).cong (g := fun _ => 0) (fun y => flag_false (Ne.symm (hh y)))).trans
      (Law.const _ _)
  rw [← h] at he
  have hp : 0 < (wordLaw A (m*n)).E (fun v => flag (val A (m*n) l v = z)) :=
    sum_pos' (fun _ _ => mul_nonneg ((wordLaw A _).pos _) (flag_nonneg _))
      ⟨x,mem_univ _,by simpa [z] using Free.full_word A _ x⟩
  exact hp.ne' he

lemma diff_pair (n : ℕ) (t : ℝ) : Diff A |l| (2*n) (C.b*t) ↔ Diff C.A (l^2) n t := by
  rw [diff_abs]
  constructor
  · rintro ⟨⟨x,y⟩,hx⟩
    obtain ⟨u,hu⟩ := ungrouped_range C x
    obtain ⟨v,hv⟩ := ungrouped_range C y
    refine ⟨(u,v),?_⟩
    change val A (2*n) l x-val A (2*n) l y = _ at hx
    rw [hu,hv,add_sub_add_left_eq_sub,← mul_sub] at hx
    exact mul_left_cancel₀ C.pos.ne' hx
  rintro ⟨⟨u,v⟩,rfl⟩
  obtain ⟨x,hx⟩ := Low.grouped_range C u
  obtain ⟨y,hy⟩ := Low.grouped_range C v
  exact ⟨(x,y),by simp only [difVal,hx,hy];ring⟩

end
end Astra.Oriented
