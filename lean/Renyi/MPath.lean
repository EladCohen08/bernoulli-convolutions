import Renyi.MShannon
import Renyi.SqBall

/-! # Observing a geometric sum along an orbit -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Many (Alphabet Word val partialSum)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ}

/-- The digit observation and the time evolution carry no independence conditions. -/
structure Path (T : Ω → Ω) (l : ℝ) (α : Type) [Fintype α] [MeasurableSpace α] where
  A : Alphabet α
  f : Ω → α
  mf : Measurable f
  mt : Measurable T
  pos : 0 < l
  lt : l < 1

namespace Path
variable (U : Path T l α)

def symbols (x : Ω) (i : ℕ) := U.f (T^[i] x)

omit [MeasurableSingletonClass α] in
lemma measurable_symbols : Measurable U.symbols :=
  Measurable.of_eval fun i => U.mf.comp (U.mt.iterate i)

omit [MeasurableSingletonClass α] in
include U in
lemma card_bound (n : ℕ) :
    (Fintype.card (Word α n):ℝ) ≤ exp (log (Fintype.card α) * n) := by
  have : Nonempty α := ⟨U.A.left⟩
  have hp : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,← Real.log_pow,exp_log (pow_pos hp _)]

def code : Code T where
  read n x := partialSum U.A l n (U.symbols x)
  pool := Renyi.atoms U.A l
  mem n x := by
    refine mem_image.mpr ⟨Many.first n (U.symbols x),mem_univ _,?_⟩
    rw [partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  meas n := by
    have hm : Measurable (partialSum U.A l n) :=
      Finset.measurable_sum _ (fun i _ => Many.measurable_term U.A l i)
    exact hm.comp U.measurable_symbols
  merge m a b := a+l^m*b
  append m n x := by
    unfold partialSum
    rw [sum_range_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [symbols,pow_add,mul_assoc]
    rw [Nat.add_comm m i,Function.iterate_add_apply]
  cancel m a := fun _ _ h => mul_left_cancel₀ (pow_pos U.pos m).ne' (add_left_cancel h)
  size := log (Fintype.card α)
  size_nn := by
    have : Nonempty α := ⟨U.A.left⟩
    exact log_nonneg (by exact_mod_cast Fintype.card_pos)
  count n := (Nat.cast_le.mpr card_image_le).trans (U.card_bound n)

def project (x : Ω) := Many.series U.A l (U.symbols x)

lemma measurable_project : Measurable U.project :=
  (Many.measurable_series _ _).comp U.measurable_symbols

def image (P : Measure Ω) := P.map U.project

instance (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure (U.image P) :=
  ⟨by rw [image,Measure.map_apply U.measurable_project MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

lemma read_mem (n : ℕ) (x : Ω) : U.code.read n x ∈ Set.range (val U.A n l) := by
  obtain ⟨u,_,hu⟩ := mem_image.mp (show U.code.read n x ∈ Renyi.atoms U.A l n from U.code.mem n x)
  exact ⟨u,hu⟩

lemma tail (n : ℕ) (x : Ω) :
    dist (U.project x) (U.code.read n x) ≤ (1/(1-l))*l^n := by
  rw [Real.dist_eq,mul_comm]
  exact Square.partial_error U.A U.pos U.lt n _

end Path
end
end Astra.Stationary
