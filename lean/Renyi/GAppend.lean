import Renyi.GScale
import Renyi.OGroupEntropy

/-! # Stability under a final incomplete block -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet val)
variable {α : Type} [Fintype α] {A : Alphabet α} {q : ℝ} {L : ℕ}

lemma suffix_bound (A : Alphabet α) (l : ℝ) (hq : 1 < q) (m n : ℕ) (T : ℝ) :
    moment A l q (m+n) T ≤ 5^(q-1) * moment A l q m T := by
  let Y := fun y x => T*(val A m l x+l^m*val A n l y)
  let K := fun y => hist (wordLaw A m) (fun x => ⌊Y y x⌋)
  have he : hist (wordLaw A (m+n)) (digit T (val A (m+n) l)) =
      fun i => (wordLaw A n).E fun y => K y i := by
    ext i
    rw [hist,Law.pr,append_E,Law.swap]
    simp only [K,hist,Law.pr,digit,Y,Many.append_value]
  unfold moment
  apply Budget.en_le
  rw [he]
  apply Free.mean_budget (wordLaw A n) hq (K := K) (fun _ => hist_nn _ _)
  intro y
  apply regrid hq (fun x => T*val A m l x) (Y y)
    (en_budget (wordLaw A m) (digit T (val A m l)) (by linarith : 0 < q))
    le_rfl (T*l^m*val A n l y)
  intro x; unfold Y; ring

variable [MeasurableSpace α] [MeasurableSingletonClass α] {l : ℝ}

lemma group_bound (D : Grouping A l L) (hq : 1 < q) (n : ℕ) (T : ℝ) :
    moment A l q (L*n) T ≤ 5^(q-1) * moment D.A (l^L) q n (T*D.b) := by
  let Y := fun x => T*(offset D n+D.b*val D.A n (l^L) x)
  have he : hist (wordLaw A (L*n)) (digit T (val A (L*n) l)) =
      hist (wordLaw D.A n) (fun x => ⌊Y x⌋) := by
    ext i
    exact grouped_expectation D n (fun v => flag (⌊T*v⌋ = i))
  unfold moment
  apply Budget.en_le
  rw [he]
  refine regrid hq (fun x => T*D.b*val D.A n (l^L) x) Y
    (en_budget (wordLaw D.A n) (digit (T*D.b) (val D.A n (l^L))) (by linarith : 0 < q))
    le_rfl (T*offset D n) ?_
  intro x; unfold Y; ring

end
end Astra.Resolution
