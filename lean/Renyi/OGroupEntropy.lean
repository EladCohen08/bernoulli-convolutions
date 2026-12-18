import Renyi.OChunks

/-! # Blocking preserves all finite word entropies, including exact overlaps -/
open MeasureTheory Filter Topology Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet val seqLaw law partialSum)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l q : ℝ} {m : ℕ} (C : Grouping A l m)

def offset (n : ℕ) := ∑ i ∈ range n, (l^m)^i*C.c

lemma grouped_expectation (n : ℕ) (f : ℝ → ℝ) :
    (wordLaw A (m*n)).E (fun x => f (val A (m*n) l x)) =
      (wordLaw C.A n).E (fun x => f (offset C n + C.b * val C.A n (l^m) x)) := by
  let g := fun x => f (offset C n + C.b*x)
  have hm : Measurable (partialSum C.A (l^m) n) :=
    Finset.measurable_sum _ (fun i _ => Many.measurable_term C.A (l^m) i)
  have he : Integrable (fun ω => g (partialSum C.A (l^m) n ω)) ((seqLaw A).map (chunks m)) := by
    rw [seq_group C]
    exact partial_int C.A _ _ g
  change Many.prefixTest A l (m*n) f = Many.prefixTest C.A (l^m) n g
  rw [← Many.prefix_expectation,← Many.prefix_expectation,← seq_group C,
    integral_map (measurable_chunks _).aemeasurable he.aestronglyMeasurable]
  simp only [prefix_chunk C,g,offset]

theorem grouped_Z (hq : 1 < q) (n : ℕ) :
    Renyi.Z A l q (m*n) = Renyi.Z C.A (l^m) q n := by
  let f := fun t => (wordLaw A (m*n)).pr (fun x => val A (m*n) l x = t)
  have he (t) : f (offset C n + C.b * t) =
      (wordLaw C.A n).pr (fun y => val C.A n (l^m) y = t) := by
    unfold f Law.pr
    rw [grouped_expectation C n (fun u => flag (u = offset C n + C.b * t))]
    simp only [add_right_inj,mul_right_inj' C.pos.ne']
  rw [← exact_en,← exact_en,en_cell _ _ hq,en_cell _ _ hq]
  simp_rw [Law.cell_eq]
  rw [grouped_expectation C n (fun t => f t ^ (q-1))]
  simp only [he]

theorem grouped_h (hm : 0 < m) (hq : 1 < q) :
    Renyi.h C.A (l^m) q = m * Renyi.h A l q := by
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hh := ((Renyi.h_limit A l hq).comp ht).const_mul (m:ℝ)
  refine tendsto_nhds_unique (Renyi.h_limit C.A (l^m) hq) (hh.congr fun n => ?_)
  simp only [Function.comp_apply,Renyi.H,grouped_Z C hq,Nat.cast_mul]
  field_simp

end
end Astra.Orders
#print axioms Astra.Orders.grouped_h
#print axioms Astra.Orders.grouped_law
