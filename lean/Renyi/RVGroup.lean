import Renyi.RVGeometry

/-! # Normalizing a signed block keeps the exact information cost -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw)
variable (C : Grouping A l m)

lemma signed_group (hm : 0 < m) (hu : |l| < 1) :
    law A l = (law C.A (l^m)).map (fun x => C.c/(1-l^m)+C.b*x) := by
  have hl : |l^m| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hu hm.ne'
  have he (ω : ℕ → α) :
      Many.series A l ω = C.c/(1-l^m) + C.b*Many.series C.A (l^m) (chunks m ω) := by
    have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
    have hh := ((Square.signed_sum A hu ω).hasSum.tendsto_sum_nat).comp ht
    have ht' := ((hasSum_geometric_of_abs_lt_one hl).mul_right C.c).tendsto_sum_nat.add
      ((Square.signed_sum C.A hl (chunks m ω)).hasSum.tendsto_sum_nat.const_mul C.b)
    rw [mul_comm _ C.c,← div_eq_mul_inv] at ht'
    exact tendsto_nhds_unique hh (ht'.congr fun n => (prefix_chunk C n ω).symm)
  rw [Many.law,Many.law,← seq_group C,Measure.map_map (Many.measurable_series _ _)
    (measurable_chunks _),Measure.map_map (by fun_prop)
    ((Many.measurable_series _ _).comp (measurable_chunks _))]
  exact congrArg (Measure.map · (seqLaw A)) (funext he)

lemma info_block (x : Word α m) :
    (single C.A).info C.A.d x = (wordLaw A m).info (val A m l) x := by
  rw [Low.grouped_weights C,Law.info,Law.info,Law.cell_eq,Law.cell_eq]
  unfold Law.pr
  simp only [C.digits,add_right_inj,mul_right_inj' C.pos.ne']

end
end Astra.Scenery
