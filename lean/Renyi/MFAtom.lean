import Renyi.MFPoint

/-! # Nested prefixes supply a uniform mass lower bound for the original law -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
namespace Scheme

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ} (C : Scheme A l a b)

lemma nested_atom (k : ℕ) (ω : C.Path) :
    ∃ w : Word α (C.start k), val A (C.start k) l w = C.front k ω ∧
      exp (-(a*C.start k + C.loss k)) ≤ (wordLaw A (C.start k)).cell (val A (C.start k) l) w := by
  induction k with
  | zero =>
    rw [show C.start 0 = 0 by simp [start]]
    let w : Word α 0 := fun _ => A.left
    refine ⟨w,by simp [Many.val,front],?_⟩
    have he (y : Word α 0) : val A 0 l y = val A 0 l w := by simp [Many.val]
    simp [loss,Law.cell_eq,Law.pr,he]
  | succ k ih =>
    rw [C.step,C.front_step,C.loss_step]
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := (C.family k).atom _ (ω k).property
    refine ⟨Fin.append u v,by rw [Many.append_value,hu,hv],?_⟩
    apply le_trans _ (Low.append_mass A l u v)
    apply le_trans _ (mul_le_mul hu' hv' (exp_pos _).le ((exp_pos _).le.trans hu'))
    rw [Nat.cast_add,← exp_add]
    exact le_of_eq (congrArg exp (by ring))

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma atom_to_ball (hl : 0 < l) (hu : l < 1) {n : ℕ} (w : Word α n)
    {z r : ℝ} (hz : dist z (val A n l w) ≤ radius l n) (hr : 2 * radius l n ≤ r) :
    (wordLaw A n).cell (val A n l) w ≤ (law A l).real (closedBall z r) := by
  let f := fun y => flag (y = val A n l w)
  let E := closedBall z r
  have hs : MeasurableSet E := measurableSet_closedBall
  have hi : Integrable (fun ξ => E.indicator (fun _ => (1:ℝ)) (Many.series A l ξ))
      (Many.seqLaw A) :=
    ((integrable_const _).indicator hs).comp_measurable (Many.measurable_series A l)
  rw [Law.cell_eq]
  change Many.prefixTest A l n f ≤ (law A l).real E
  rw [← Many.prefix_expectation,← integral_indicator_one hs,Many.law,
    integral_map (Many.measurable_series A l).aemeasurable
      (measurable_one.indicator hs).aestronglyMeasurable]
  apply integral_mono (partial_int A l n _) hi
  intro ξ
  change flag _ ≤ flag (Many.series A l ξ ∈ E)
  apply flag_mono
  intro he
  rw [mem_closedBall,dist_comm]
  have ht := partial_error A hl hu n ξ
  rw [← Real.dist_eq,he,dist_comm] at ht
  linarith [dist_triangle z (val A n l w) (Many.series A l ξ)]

lemma lower_ball (hl : 0 < l) (hu : l < 1) (k : ℕ) (ω : C.Path) {r : ℝ}
    (hr : 2 * radius l (C.start k) ≤ r) :
    exp (-(a*C.start k+C.loss k)) ≤ (law A l).real (closedBall (C.point ω) r) := by
  obtain ⟨w,hw,he⟩ := C.nested_atom k ω
  exact he.trans (atom_to_ball hl hu w (by rw [hw]; exact C.distance hl hu k ω) hr)

end Scheme

end
end Astra.Multifractal
