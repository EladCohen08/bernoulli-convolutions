import Renyi.WSize

/-! # Conditional expectation of the final prefix information -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (β : ℝ) {m n : ℕ}

/-- Expected excess log probability at a fixed horizon after seeing n letters. -/
def future (n k : ℕ) (x : Word α n) :=
  (wordLaw A k).E (fun y => excess A β (n+k) (Fin.append x y))

lemma future_mean (n k : ℕ) :
    (wordLaw A n).E (future A β n k) = (wordLaw A (n+k)).E (excess A β (n+k)) :=
  (append_E A n k _).symm

lemma excess_cast {n k : ℕ} (h : n = k) (w : Word α k) :
    excess A β n (w ∘ Fin.cast h) = excess A β k w := by
  subst k; rfl

lemma future_step (x : Word α n) (m k : ℕ) :
    (wordLaw A m).E (fun y => future A β (n+m) k (Fin.append x y)) =
      future A β n (m+k) x := by
  unfold future
  rw [append_E A m k]
  apply Law.cong
  intro y
  apply Law.cong
  intro z
  rw [Fin.append_assoc,excess_cast]

namespace Size
variable {A β} {K : ℝ} (h : Size A β K)
include h

lemma future_lower (x : Word α n) (k : ℕ) :
    excess A β n x - K ≤ future A β n k x := by
  have ht := (wordLaw A k).mono (excess_append A β x)
  rw [Law.add,Law.const] at ht
  unfold future
  linarith [h.floor_mean k]

lemma positive (n k : ℕ) :
    (wordLaw A n).E (fun x => max (future A β n k x) 0) ≤ 2*K := by
  have ht := (wordLaw A n).mono (f := fun x => max (future A β n k x) 0)
    (g := fun x => future A β n k x + (K+exp (-excess A β n x))) (fun x => by
      apply max_le
      · exact le_add_of_nonneg_right (add_nonneg h.pos.le (exp_pos _).le)
      linarith [h.future_lower x k,add_one_le_exp (-excess A β n x)])
  rw [Law.add,Law.add,Law.const,future_mean] at ht
  linarith [h.mean (n+k),h.inverse n]

end Size

end
end Astra.Spacing
