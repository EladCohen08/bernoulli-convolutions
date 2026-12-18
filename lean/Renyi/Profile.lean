import Renyi.TransformLow

/-! # The discrete entropy profile of a normalized finite alphabet -/
open Real Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace Astra.Low
open Many (Alphabet)
open RandomSeries (transform)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ) {q : ℝ}

def discrete (r : ℝ≥0∞) (n : ℕ) :=
  if r = ⊤ then -log (Orders.topAtom A l n)
  else if r = 1 then Many.entropy A l n else Renyi.H A l r.toReal n

def rates (r : ℝ≥0∞) :=
  if r = ⊤ then Orders.hTop A l
  else if r = 1 then Many.rate A l else Renyi.h A l r.toReal

lemma rates_inf (r : ℝ≥0∞) :
    rates A l r = ⨅ n : ℕ, discrete A l r (n+1) / ((n:ℝ)+1) := by
  by_cases ht : r = ⊤
  · simp only [rates,discrete,ht,↓reduceIte,Orders.hTop]
  by_cases he : r = 1
  · simp only [rates,discrete,he,↓reduceIte,ENNReal.one_ne_top,Many.rate]
  simp only [rates,discrete,ite_eq_right ht,ite_eq_right he,Renyi.h]

lemma cast_ne_one (hq : 0 ≤ q) (he : q ≠ 1) : ENNReal.ofReal q ≠ 1 := by
  intro h
  apply he
  simpa only [ENNReal.toReal_ofReal hq,ENNReal.toReal_one] using congrArg ENNReal.toReal h

lemma rates_finite (hq : 0 ≤ q) (he : q ≠ 1) :
    rates A l (ENNReal.ofReal q) = Renyi.h A l q := by
  rw [rates,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (cast_ne_one hq he),
    ENNReal.toReal_ofReal hq]

lemma rates_high (hq : 1 < q) : rates A l (ENNReal.ofReal q) = Renyi.h A l q :=
  rates_finite A l (zero_le_one.trans hq.le) hq.ne'

lemma discrete_limit (r : ℝ≥0∞) :
    Tendsto (fun n : ℕ => discrete A l r n / n) atTop (𝓝 (rates A l r)) := by
  by_cases ht : r = ⊤
  · simp only [discrete,rates,ht,↓reduceIte]
    exact Orders.topAtom_limit A l
  by_cases he : r = 1
  · simp only [discrete,rates,ite_eq_right ht,ite_eq_left he]
    exact Many.entropy_limit A l
  simp only [discrete,rates,ite_eq_right ht,ite_eq_right he]
  have h : r.toReal ≠ 1 := by
    intro h
    apply he
    rw [← ENNReal.ofReal_toReal ht,h,ENNReal.ofReal_one]
  rcases lt_or_gt_of_ne h with h1|h1
  · exact RandomSeries.low_limit A l h1
  exact Renyi.h_limit A l h1

variable {l}

lemma gap_pos (hl : l ≠ 0) (hu : |l| < 1) : 0 < log |l|⁻¹ :=
  log_pos ((one_lt_inv₀ (abs_pos.mpr hl)).mpr hu)

lemma high_identity (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q) :
    transform (rates A l) (log |l|⁻¹) (ENNReal.ofReal q) =
      min 1 (Renyi.h A l q / log |l|⁻¹) := by
  rw [RandomSeries.transform_high hq (gap_pos hl hu),rates_high A l hq]
  intro v hv hv'
  rw [rates_high A l hv,rates_high A l hq]
  exact Renyi.h_anti A l hv hv'

lemma low_identity (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q) (he : q < 1) :
    transform (rates A l) (log |l|⁻¹) (ENNReal.ofReal q) = lowDim A l q :=
  RandomSeries.transform_low A hl hu hq he (fun _ hs hs' => rates_finite A l hs hs'.ne)

lemma top_identity (hl : l ≠ 0) (hu : |l| < 1) :
    transform (rates A l) (log |l|⁻¹) ⊤ = min 1 (Orders.hTop A l / log |l|⁻¹) := by
  rw [RandomSeries.transform_top (gap_pos hl hu)]
  · simp only [rates,↓reduceIte]
  intro v hv
  rw [rates_high A l hv]
  exact (Orders.hTop_sandwich A l hv).1

lemma one_identity (hl : l ≠ 0) (hu : |l| < 1) :
    transform (rates A l) (log |l|⁻¹) 1 = min 1 (Many.rate A l / log |l|⁻¹) := by
  rw [RandomSeries.transform_one _ (gap_pos hl hu)]
  simp [rates]

lemma dim_of_exponent {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {d : ℝ} (he : q ≠ 1) (h : Orders.HasLqDimension μ q d) :
    RandomSeries.HasDimension μ q d := by
  have hh := h.div_const (q-1)
  rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr he)] at hh
  refine hh.congr fun r => ?_
  simp only [Orders.moment,div_eq_mul_inv,mul_inv_rev,mul_assoc]

lemma order_cases (r : ℝ≥0∞) : r = ⊤ ∨ r = 1 ∨
    ∃ q : ℝ, r = ENNReal.ofReal q ∧ 0 ≤ q ∧ q ≠ 1 := by
  by_cases ht : r = ⊤
  · exact Or.inl ht
  by_cases he : r = 1
  · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr ⟨r.toReal,(ENNReal.ofReal_toReal ht).symm,ENNReal.toReal_nonneg,?_⟩)
  intro h
  exact he (by rw [← ENNReal.ofReal_toReal ht,h,ENNReal.ofReal_one])

end
end Astra.Low
