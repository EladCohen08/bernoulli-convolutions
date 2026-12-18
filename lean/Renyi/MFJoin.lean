import Renyi.MFExtract

/-! # Grouped sums carry the product of the original exact atom masses -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)

variable {Ω I : Type} [Fintype Ω] (P : Law Ω) {k : ℕ}

lemma info_nonnegative (hp : P.Full) (c : Ω → I) (x : Ω) : 0 ≤ P.info c x := by
  rw [Law.info,neg_nonneg]
  refine log_nonpos (P.cell_pos hp _ _).le ?_
  rw [Law.cell_eq]
  exact P.le fun _ => flag_one _

lemma iid_info (hp : P.Full) (c : Ω → I) (x : Word Ω k) (Y : Word Ω k → ℝ)
    (h : ∀ z : Word Ω k, (∀ i, c (z i) = c (x i)) → Y z = Y x) :
    exp (-total (P.info c) x) ≤ (P.iid (Fin k)).cell Y x := by
  have hprod (i : Fin k) : exp (-P.info c (x i)) =
      P.E (fun y => flag (c y = c (x i))) := by
    rw [Law.info,neg_neg,exp_log (P.cell_pos hp _ _),Law.cell_eq]
    rfl
  rw [total,← Finset.sum_neg_distrib,exp_sum]
  simp_rw [hprod]
  rw [← P.iid_product (fun i y => flag (c y = c (x i))),Law.cell_eq]
  apply Law.mono
  intro z
  by_cases hh : ∀ i, c (z i) = c (x i)
  · simp [hh,h z hh]
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  rw [prod_eq_zero (mem_univ i) (flag_false hi)]
  exact flag_nonneg _

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l : ℝ} {m : ℕ} (C : Grouping A l m)

lemma grouped_mass (x : Word (Word α m) k) :
    ∃ y : Word α (m*k),
      val A (m*k) l y = offset C k + C.b * val C.A k (l^m) x ∧
      exp (-total ((wordLaw A m).info (val A m l)) x) ≤
        (wordLaw A (m*k)).cell (val A (m*k) l) y := by
  obtain ⟨y,hy⟩ := Low.grouped_range C x
  refine ⟨y,hy,?_⟩
  have hh : (wordLaw A (m*k)).cell (val A (m*k) l) y =
      (wordLaw C.A k).cell (val C.A k (l^m)) x := by
    rw [Law.cell_eq,Law.cell_eq,Law.pr,Law.pr,hy]
    rw [grouped_expectation C k (fun u => flag (u = offset C k + C.b * val C.A k (l^m) x))]
    simp only [add_right_inj,mul_right_inj' C.pos.ne']
  rw [hh]
  change _ ≤ ((single C.A).iid (Fin k)).cell (val C.A k (l^m)) x
  rw [Low.grouped_weights C]
  refine iid_info (wordLaw A m) (Free.full_word A m) _ _ _ ?_
  intro z hz
  apply sum_congr rfl
  intro i _
  have hd := hz i
  rw [C.digits,C.digits,add_right_inj,mul_right_inj' C.pos.ne'] at hd
  simp only [Many.term,hd]

end
end Astra.Multifractal
