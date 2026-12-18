import Renyi.WFuture

/-! # A fixed heavy word forces growth of a bounded convex moment -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β K : ℝ} {n m : ℕ}

def payoff (K u : ℝ) := max (u-8*K) 0
def premium (A : Alphabet α) (β K : ℝ) (n k : ℕ) :=
  (wordLaw A n).E (fun x => payoff K (future A β n k x))

lemma payoff_mean {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → ℝ) :
    payoff K (P.E f) ≤ P.E (fun x => payoff K (f x)) := by
  apply max_le
  · have h := P.mono (f := fun x => f x-8*K) (g := fun x => payoff K (f x))
      (fun _ => le_max_left ..)
    rwa [P.sub,P.const] at h
  exact P.nonneg fun _ => le_max_right ..

namespace Size
variable (h : Size A β K) {y : Word α m}
include h

lemma premium_le (n k : ℕ) : premium A β K n k ≤ 2*K :=
  le_trans (Law.mono _ (fun x => max_le_max (sub_le_self _ (show 0 ≤ 8*K by linarith [h.pos])) le_rfl))
    (h.positive n k)

lemma crossing (hy : 16*K ≤ excess A β m y) (x : Word α n) (k : ℕ) :
    payoff K (future A β n (m+k) x) +
    (wordLaw A m).w y *
      (K - exp (-excess A β n x)/4 - max (future A β n (m+k) x) 0/8) ≤
    (wordLaw A m).E (fun z => payoff K (future A β (n+m) k (Fin.append x z))) := by
  let u := future A β n (m+k) x
  let v z := future A β (n+m) k (Fin.append x z)
  have hp := (wordLaw A m).pos y
  have h0 := le_max_right u 0
  have he := exp_pos (-excess A β n x)
  by_cases hs : K - exp (-excess A β n x)/4 - max u 0/8 ≤ 0
  · have hh := payoff_mean (K := K) (wordLaw A m) v
    unfold v at hh
    rw [future_step] at hh
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp hs)).trans hh
  have hu : u-8*K ≤ 0 := by linarith [le_max_left u 0]
  have hx : -4*K ≤ excess A β n x := by linarith [add_one_le_exp (-excess A β n x)]
  have hz : K ≤ v y - 8*K := by
    unfold v
    linarith [h.future_lower (Fin.append x y) k,excess_append A β x y,h.pos]
  change payoff K u + _ ≤ _
  rw [payoff,max_eq_right hu,zero_add]
  refine le_trans ?_ (single_le_sum (f := fun z => (wordLaw A m).w z * payoff K (v z))
    (fun z _ => mul_nonneg ((wordLaw A m).pos z) (le_max_right ..)) (mem_univ y))
  apply mul_le_mul_of_nonneg_left _ hp
  exact le_trans (by change K - _ - max u 0 / 8 ≤ K; linarith) (hz.trans (le_max_left ..))

end Size

end
end Astra.Spacing
