import Renyi.MReweight
import Renyi.MDecay

/-! # The independent block reference measure and its projected words -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val seqLaw first)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {m : ℕ} {l K t u a : ℝ} (C : Grouping A l m)
    {R : Law (Word α m)} (hr : R.Full)

def draw (w : ℕ → Word α m) :=
  C.c / (1-l^m) + C.b * Many.series C.A (l^m) w

lemma measurable_draw : Measurable (draw C) :=
  measurable_const.add (measurable_const.mul (Many.measurable_series _ _))

def reference := (seqLaw (Low.reweight C hr)).map (draw C)

instance : IsProbabilityMeasure (reference C hr) :=
  ⟨by rw [reference,Measure.map_apply (measurable_draw C) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

lemma reference_dimension (hl : 0 < l) (hu : l^m < 1)
    (hK : 0 < K) (hk : Many.ListBound A l (val A m l) K)
    (hp : 0 < u) (hR : ∀ x, R.cell (val A m l) x ≤ u*exp (-t))
    (ha : a < -log (l^m)) (hb : a < t - log u - log K) :
    ∃ d : ℝ, HasLqDimension (reference C hr) 2 d ∧ a < d * (-log (l^m)) := by
  let B := Low.reweight C hr
  have hh := signed_dimension B (pow_pos hl m).ne'
    (by rwa [abs_of_pos (pow_pos hl m)]) (by norm_num : (1:ℝ)<2)
  rw [abs_of_pos (pow_pos hl m),log_inv] at hh
  have he : reference C hr = (Many.law B (l^m)).map (fun x => C.c / (1-l^m) + C.b*x) := by
    rw [Many.law,Measure.map_map (by fun_prop) (Many.measurable_series _ _)]
    rfl
  rw [he]
  refine ⟨_,affine_dimension _ C.pos (by norm_num) hh,?_⟩
  rw [← div_lt_iff₀ (neg_pos.mpr (log_neg (pow_pos hl m) hu)),lt_min_iff]
  exact ⟨(div_lt_one (neg_pos.mpr (log_neg (pow_pos hl m) hu))).mpr ha,
    div_lt_div_of_pos_right (hb.trans_le (reweight_second C hr hl hK hk hp hR))
      (neg_pos.mpr (log_neg (pow_pos hl m) hu))⟩

def readWord (k : ℕ) (w : Word (Word α m) k) :=
  offset C k + C.b * val C.A k (l^m) w

def width := (|C.c|+C.b) * (1/(1-l^m))

omit [MeasurableSingletonClass α] in
lemma width_pos (hu : l^m < 1) : 0 < width C :=
  mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) C.pos) (one_div_pos.mpr (sub_pos.mpr hu))

omit [MeasurableSingletonClass α] in
lemma offset_tail (hu : l^m < 1) (k : ℕ) :
    C.c/(1-l^m) - offset C k = (l^m)^k * (C.c/(1-l^m)) := by
  induction k with
  | zero => simp [Orders.offset]
  | succ k ih =>
    unfold Orders.offset at *
    rw [sum_range_succ,← sub_sub,ih,pow_succ]
    field_simp [(sub_pos.mpr hu).ne']
    ring

omit [MeasurableSingletonClass α] in
lemma draw_tail (hl : 0 < l) (hu : l^m < 1) (k : ℕ) (w : ℕ → Word α m) :
    dist (draw C w) (readWord C k (first k w)) ≤ width C * (l^m)^k := by
  have he : val C.A k (l^m) (first k w) = Many.partialSum C.A (l^m) k w := by
    rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  rw [Real.dist_eq,draw,readWord,he,add_sub_add_comm,offset_tail C hu,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos C.pos,abs_of_pos (pow_pos (pow_pos hl m) k),
    abs_div,abs_of_pos (sub_pos.mpr hu)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (partial_error C.A (pow_pos hl m) hu k w) C.pos.le)).trans_eq ?_
  unfold Renyi.radius width
  ring

end
end Astra.Stationary
