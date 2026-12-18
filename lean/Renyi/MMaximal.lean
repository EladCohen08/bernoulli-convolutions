import Renyi.Statement
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # The maximal estimate for visits to one measurable set -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Stationary
noncomputable section
variable {Ω : Type}

def visits (T : Ω → Ω) (B : Set Ω) (n : ℕ) (x : Ω) : ℝ :=
  ∑ i ∈ range n, B.indicator 1 (T^[i] x)

variable {T : Ω → Ω} {B : Set Ω} {δ : ℝ}

lemma visits_add (m n : ℕ) (x : Ω) :
    visits T B (m+n) x = visits T B m x + visits T B n (T^[m] x) := by
  rw [visits,visits,visits,sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [add_comm m i,Function.iterate_add_apply]

lemma visits_nn (n : ℕ) (x : Ω) : 0 ≤ visits T B n x :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma visits_cons (n : ℕ) (x : Ω) :
    visits T B (n+1) x = B.indicator 1 x + visits T B n (T x) := by
  rw [add_comm,visits_add]
  simp [visits]

def reserve (T : Ω → Ω) (B : Set Ω) (δ : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (B.indicator 1 x - δ + reserve T B δ n (T x))

lemma reserve_nn (n : ℕ) (x : Ω) : 0 ≤ reserve T B δ n x := by
  cases n <;> simp [reserve]

lemma reserve_inc (x : Ω) : Monotone (fun n => reserve T B δ n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact reserve_nn _ _
  | succ n ih =>
    rw [reserve, reserve]
    exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

lemma reserve_dominates (n : ℕ) (x : Ω) :
    visits T B n x - n*δ ≤ reserve T B δ n x := by
  induction n generalizing x with
  | zero => simp [reserve,visits]
  | succ n ih =>
    rw [visits_cons,reserve,Nat.cast_succ]
    exact le_max_of_le_right (by linarith only [ih (T x)])

lemma reserve_bound (hd : 0 < δ) (n : ℕ) (x : Ω) : reserve T B δ n x ≤ n := by
  induction n generalizing x with
  | zero => simp [reserve]
  | succ n ih =>
    have h : B.indicator (1 : Ω → ℝ) x ≤ 1 := by
      by_cases h : x ∈ B <;> simp [h]
    rw [reserve,Nat.cast_succ]
    exact max_le (by positivity) (by linarith [ih (T x)])

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma reserve_meas (hT : Measurable T) (hB : MeasurableSet B) (δ : ℝ) (n : ℕ) :
    Measurable (reserve T B δ n) := by
  induction n with
  | zero => simp only [show reserve T B δ 0 = fun _ => 0 by rfl]; exact measurable_const
  | succ n ih =>
    exact measurable_const.max (((measurable_const.indicator hB).sub measurable_const).add
      (ih.comp hT))

lemma maximal_finite (hT : MeasurePreserving T P P) (hB : MeasurableSet B)
    (hd : 0 < δ) (n : ℕ) :
    δ * P.real {x | 0 < reserve T B δ n x} ≤ P.real B := by
  let g := reserve T B δ n
  let E := {x | 0 < g x}
  have hm : Measurable g := reserve_meas hT.measurable hB _ _
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have hi : Integrable g P := Integrable.of_bound hm.aestronglyMeasurable n
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (reserve_nn n x)]
      exact reserve_bound hd n x)
  have hj : Integrable (fun x => g (T x)) P := by
    have hi' : Integrable g (P.map T) := by rwa [hT.map_eq]
    exact hi'.comp_measurable hT.measurable
  have he : (∫ x, g (T x) ∂P) = ∫ x, g x ∂P := by
    rw [← integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable,hT.map_eq]
  have hx (x : Ω) : δ * E.indicator (1 : Ω → ℝ) x ≤ B.indicator 1 x + g (T x) - g x := by
    by_cases hh : x ∈ E
    · rw [Set.indicator_of_mem hh,Pi.one_apply,mul_one]
      have hs : g x ≤ B.indicator 1 x - δ + g (T x) := by
        change 0 < reserve T B δ n x at hh
        change reserve T B δ n x ≤ _ + reserve T B δ n (T x)
        cases n with
        | zero => simp [reserve] at hh
        | succ n =>
          rw [reserve] at hh ⊢
          rw [max_eq_right ((lt_max_iff.mp hh).resolve_left (lt_irrefl _)).le]
          exact add_le_add le_rfl (reserve_inc (T x) (Nat.le_succ _))
      linarith
    rw [Set.indicator_of_notMem hh,mul_zero]
    have h0 : g x ≤ 0 := le_of_not_gt hh
    have h1 : 0 ≤ B.indicator (1 : Ω → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : 0 ≤ g (T x) := reserve_nn _ _
    linarith
  have hb : Integrable (B.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator hB
  have ht : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator hE
  have hh := integral_mono (ht.const_mul δ) ((hb.add hj).sub hi) hx
  rw [integral_const_mul,integral_indicator_one hE] at hh
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hb.add hj) hi] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hb hj,integral_indicator_one hB,he,add_sub_cancel_right] at hh
  exact hh

theorem maximal_visits (hT : MeasurePreserving T P P) (hB : MeasurableSet B)
    (hd : 0 < δ) : P.real {x | ∃ n : ℕ, n*δ < visits T B n x} ≤ P.real B / δ := by
  let E (n : ℕ) := {x | 0 < reserve T B δ n x}
  have hm : Monotone E := by
    intro i j ha x hx
    exact (show 0 < reserve T B δ i x from hx).trans_le (reserve_inc x ha)
  have h : {x | ∃ n : ℕ, n*δ < visits T B n x} ⊆ ⋃ n, E n := by
    rintro x ⟨n,hn⟩
    exact Set.mem_iUnion.mpr ⟨n,(sub_pos.mpr hn).trans_le (reserve_dominates n x)⟩
  refine (measureReal_mono h).trans ?_
  have ht : Tendsto (fun n => P.real (E n)) atTop (𝓝 (P.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    (le_div_iff₀' hd).mpr (maximal_finite hT hB hd n))

end
end Astra.Stationary
