import Renyi.FMask

/-! # Resampling a contiguous subword -/
open Real Finset Function
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
open Orders (block amp append_E)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {n M d : ℕ} {β : ℝ}

/-- A resampling map which fixes the letters outside a specified subword. -/
structure Cut (A : Alphabet α) (β : ℝ) (n M d : ℕ) where
  read : Word α M → Word α n
  put : Word α M → Word α n → Word α M
  get : ∀ x y, read (put x y) = y
  twice : ∀ x y z, put (put x y) z = put x z
  change : ∀ x y, block A β M (put x y) = block A β M x +
    β⁻¹^d*(block A β n y - block A β n (read x))
  replace : ∀ f, (wordLaw A M).E (fun x => (wordLaw A n).E (fun y => f (put x y))) =
    (wordLaw A M).E f

lemma cut_exists (A : Alphabet α) (β : ℝ) (h : d+n ≤ M) : Nonempty (Cut A β n M d) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  let f := Fin.appendEquiv (α := α) d n
  let g := Fin.appendEquiv (α := α) (d+n) l
  let read := fun x => (f.symm (g.symm x).1).2
  let put := fun x y => g (f ((f.symm (g.symm x).1).1,y),(g.symm x).2)
  have he (x : Word α d) (y : Word α n) (z : Word α l) (t : Word α n) :
      put (Fin.append (Fin.append x y) z) t = Fin.append (Fin.append x t) z := by
    change put (g (f (x,y),z)) t = g (f (x,t),z)
    simp only [put,Equiv.symm_apply_apply]
  refine ⟨read,put,?_,?_,?_,?_⟩
  · intro x y
    simp only [read,put,Equiv.symm_apply_apply]
  · intro x y z
    simp only [put,Equiv.symm_apply_apply]
  · intro x y
    obtain ⟨⟨v,z⟩,rfl⟩ := g.surjective x
    obtain ⟨⟨u,w⟩,rfl⟩ := f.surjective v
    have hr : read (g (f (u,w),z)) = w := by simp [read]
    rw [hr]
    change block A β _ (put (Fin.append (Fin.append u w) z) y) =
      block A β _ (Fin.append (Fin.append u w) z) + _
    rw [he]
    simp only [block,Many.append_value]
    ring
  · intro q
    rw [append_E,append_E,append_E,append_E]
    apply Law.cong
    intro u
    simp only [he]
    rw [Law.const,Law.swap]

namespace Cut
variable (C : Cut A β n M d)

lemma conditioned {B : Type} (c : Word α n → B) (f : Word α M → ℝ) :
    (wordLaw A M).E (fun x => ((wordLaw A n).given c (C.read x)).E
      (fun y => f (C.put x y))) = (wordLaw A M).E f := by
  rw [← C.replace f,← C.replace (fun x => ((wordLaw A n).given c (C.read x)).E
      (fun y => f (C.put x y)))]
  apply Law.cong
  intro x
  simp only [C.get,C.twice]
  exact (wordLaw A n).tower (full_word A n) _ _

lemma past_conditioned {B I : Type} [Fintype I] [DecidableEq I] (i : I)
    (c : Word α n → B) (f : (I → Word α M) → ℝ) :
    ((wordLaw A M).iid I).E (fun x => ((wordLaw A n).given c (C.read (x i))).E
      (fun y => f (update x i (C.put (x i) y)))) = ((wordLaw A M).iid I).E f := by
  rw [← (wordLaw A M).resample i f,← (wordLaw A M).resample i]
  apply Law.cong
  intro x
  simp only [update_self,update_idem]
  exact C.conditioned c (fun z => f (update x i z))

end Cut
end
end Astra.Free
