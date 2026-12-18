import Renyi.NTransfer

/-! # Projection of the comparison law at block scales -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val first seqLaw)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l D : ℝ} {m : ℕ}
    {A : Alphabet α} (C : Grouping A l m)
    {R : Law (Word α m)} (hr : R.Full)

omit [MeasurableSingletonClass α] in
lemma readWord_eq (k : ℕ) (w : Word (Word α m) k) :
    readWord C k w = ∑ i, (l^m)^i.val * val A m l (w i) := by
  rw [readWord,Orders.offset,← Fin.sum_univ_eq_sum_range,Many.val,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [C.digits,Many.term]; ring

lemma word_avg (k : ℕ) (g : ℝ → ℝ) :
    (∫ y, g (readWord C k (first k y)) ∂seqLaw (Low.reweight C hr)) =
      (R.iid (Fin k)).E (fun w => g (∑ i, (l^m)^i.val * val A m l (w i))) := by
  let B := Low.reweight C hr
  let f (z : ℝ) := g (Orders.offset C k + C.b*z)
  have h (y) : g (readWord C k (first k y)) = f (Many.partialSum B (l^m) k y) := by
    rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [h]
  rw [Many.prefix_expectation]
  change (R.iid (Fin k)).E (fun w => g (readWord C k w)) = _
  simp_rw [readWord_eq]

lemma word_int (k : ℕ) (g : ℝ → ℝ) :
    Integrable (fun y => g (readWord C k (first k y))) (seqLaw (Low.reweight C hr)) := by
  let f (w) := g (readWord C k w)
  exact (Integrable.of_finite (μ := (seqLaw (Low.reweight C hr)).map (first k))
    (f := f)).comp_measurable (Many.measurable_first k)

namespace Path
variable (U : Path T l α) {P : Measure Ω} [IsProbabilityMeasure P]

lemma compare (C : Grouping U.A l m) (hr : R.Full) (hD : 0 < D)
    (hd : U.code.Decoupled P m D)
    (h : ∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z) (k : ℕ)
    (g : ℝ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∫ x, g (U.code.read (m*k) x) ∂P) ≤
      (2*D)^k * ∫ y, g (readWord C k (first k y)) ∂seqLaw (Low.reweight C hr) := by
  rw [word_avg]
  exact U.iid_compare hD hd h k g hg

def bridge (U : Path T l α) (P : Measure Ω) (r z : ℝ) :=
  (U.image P).real (closedBall z ((1+1/(1-l))*r))

def stretch (C : Grouping U.A l m) := 1 + 2*(1/(1-l)) + width C

omit [MeasurableSingletonClass α] in
lemma stretch_pos (C : Grouping U.A l m) (hm : 0 < m) :
    0 < U.stretch C := add_pos (add_pos one_pos
      (mul_pos two_pos (one_div_pos.mpr (sub_pos.mpr U.lt))))
        (width_pos C (pow_lt_one₀ U.pos.le U.lt hm.ne'))

lemma bridge_left (P : Measure Ω) [IsProbabilityMeasure P] (m k : ℕ) (x : Ω) :
    (U.image P).real (closedBall (U.project x) ((l^m)^k)) ≤
      U.bridge P ((l^m)^k) (U.code.read (m*k) x) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  have h := U.tail (m*k) x
  rw [pow_mul] at h
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle y (U.project x) (U.code.read (m*k) x)]

lemma bridge_right (C : Grouping U.A l m) (hr : R.Full) (hm : 0 < m)
    (hD : 0 < D) (hd : U.code.Decoupled P m D)
    (h : ∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z)
    (k : ℕ) (y : ℕ → Word α m) :
    U.bridge P ((l^m)^k) (readWord C k (first k y)) ≤
      (2*D)^k * (reference C hr).real
        (closedBall (draw C y) ((U.stretch C+width C)*(l^m)^k)) := by
  let r := (l^m)^k
  let z := readWord C k (first k y)
  let S := closedBall z ((1+1/(1-l))*r)
  let F := closedBall (draw C y) ((U.stretch C+width C)*r)
  let G (u : ℝ) := flag (dist u z ≤ (1+2*(1/(1-l)))*r)
  have hi := U.compare C hr hD hd h k G (fun _ => flag_nonneg _)
  refine le_trans ?_ (hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · change (U.image P).real S ≤ _
    rw [← integral_indicator_one (show MeasurableSet S from measurableSet_closedBall),
      image,integral_map U.measurable_project.aemeasurable
        (measurable_one.indicator measurableSet_closedBall).aestronglyMeasurable]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _) (U.code.integrable_read P (m*k) G) ?_
    filter_upwards with x
    by_cases hx : U.project x ∈ S
    · rw [Set.indicator_of_mem hx,Pi.one_apply]
      have h1 := U.tail (m*k) x
      rw [dist_comm,pow_mul] at h1
      change dist (U.project x) z ≤ (1+1/(1-l))*((l^m)^k) at hx
      unfold G
      refine le_of_eq (Eq.symm (flag_true ?_))
      unfold r
      linarith [dist_triangle (U.code.read (m*k) x) (U.project x) z]
    rw [Set.indicator_of_notMem hx]
    exact flag_nonneg _
  change _ ≤ (reference C hr).real F
  have hb : MeasurableSet F := measurableSet_closedBall
  rw [← integral_indicator_one hb,reference,integral_map (measurable_draw C).aemeasurable
    (measurable_one.indicator hb).aestronglyMeasurable]
  refine integral_mono (word_int C hr k G) ((integrable_const (μ := reference C hr) (1:ℝ)
    |>.indicator hb).comp_measurable (measurable_draw C)) ?_
  intro w
  change G (readWord C k (first k w)) ≤ F.indicator 1 (draw C w)
  by_cases hz : dist (readWord C k (first k w)) z ≤ (1+2*(1/(1-l)))*r
  · have hu := pow_lt_one₀ U.pos.le U.lt hm.ne'
    have hw : draw C w ∈ F := by
      change dist (draw C w) (draw C y) ≤ (U.stretch C+width C)*r
      have h1 := draw_tail C U.pos hu k w
      have h2 := draw_tail C U.pos hu k y
      unfold stretch r
      unfold r z at hz
      linarith [dist_comm (draw C y) (readWord C k (first k y)),
        dist_triangle (draw C w) (readWord C k (first k w)) (draw C y),
        dist_triangle (readWord C k (first k w)) (readWord C k (first k y)) (draw C y)]
    rw [Set.indicator_of_mem hw,Pi.one_apply]
    exact flag_one _
  unfold G
  rw [flag_false hz]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Path
end
end Astra.Stationary
