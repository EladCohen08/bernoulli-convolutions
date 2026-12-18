import Renyi.LSigned
import Renyi.SpectrumStatement

/-! # A criterion at order one in terms of ball moment estimates -/
open Real Finset MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Low
open Orders
open Many (Alphabet law)
noncomputable section

/-- The high orders detect points of large mass. The low orders detect
points of small mass. We only need orders giving the two indicated bounds. -/
structure Nearby {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) : Prop where
  high : ∀ b < s, ∃ q d, 1 < q ∧ b < d ∧ HasLqDimension μ q d
  low : ∀ b > s, ∃ q d, 0 < q ∧ q < 1 ∧ d < b ∧ HasLqDimension μ q d

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
variable {μ : Measure X} [IsProbabilityMeasure μ] {s C D : ℝ}

lemma Nearby.prod_self (h : Nearby μ s) (ht : Thick μ) :
    Nearby (μ.prod μ) (2*s) := by
  constructor
  · intro b hb
    obtain ⟨q,d,hq,hd,hd'⟩ := h.high (b/2) (by linarith)
    exact ⟨q,d+d,hq,by linarith,hd'.prod hq hd'⟩
  intro b hb
  obtain ⟨q,d,hq,hu,hd,hd'⟩ := h.low (b/2) (by linarith)
  exact ⟨q,d+d,hq,hu,by linarith,ht.dimension_prod ht hu.le hd' hd'⟩

lemma Nearby.map (h : Nearby μ s) (ht : Thick μ) {f : X → Y}
    (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) :
    Nearby (μ.map f) s := by
  constructor
  · intro b hb
    obtain ⟨q,d,hq,hd',he⟩ := h.high b hb
    exact ⟨q,d,hq,hd',he.biLipschitz hq hf hc hd hi ho⟩
  intro b hb
  obtain ⟨q,d,hq,hu,hd',he⟩ := h.low b hb
  exact ⟨q,d,hq,hu,hd',ht.biLipschitz hu.le he hf hc hd hi ho⟩

lemma Nearby.affine {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Nearby ν s) (ht : Thick ν)
    (c : ℝ) {b : ℝ} (hb : 0 < b) : Nearby (ν.map (fun x => c + b*x)) s := by
  have he (x y : ℝ) : dist (c+b*x) (c+b*y) = b * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hb]
  exact h.map ht (by fun_prop) (inv_pos.mpr hb) hb
    (fun x y => by rw [he,inv_mul_cancel_left₀ hb.ne']) (fun x y => (he x y).le)

variable {α : Type} [Fintype α] (A : Alphabet α) {β q l : ℝ}

lemma entropy_from_left (n : ℕ) (l : ℝ) :
    Tendsto (fun q => Renyi.H A l q n) (𝓝[<] 1) (𝓝 (Many.entropy A l n)) := by
  have hz : HasDerivAt (fun r => Renyi.Z A l r n) (-Many.entropy A l n) 1 := by
    rw [Renyi.entropy_eq,← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum (A := fun a r => Renyi.weight A l n a ^ r) ?_
    intro a ha
    have hd := HasDerivAt.const_rpow (Renyi.weight_pos A l ha) (hasDerivAt_id' (1:ℝ))
    simpa only [Real.rpow_one,mul_one,one_mul,mul_neg,neg_neg,mul_comm] using hd
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hz.log (Renyi.z_pos A l 1 n).ne').neg).1
  simp only [Renyi.z_one,div_one,neg_neg] at ht
  refine ht.congr fun q => ?_
  simp only [slope_def_field,Pi.neg_apply,Renyi.z_one,log_one,neg_zero,sub_zero,Renyi.H]

lemma low_control (hb : 1 < β) (hq : 0 ≤ q) (he : q < 1) {m : ℕ} (hm : 0 < m) :
    pressure A β q / ((1-q)*log β) ≤ min 1 (Renyi.H A β⁻¹ q m / m / log β) := by
  have hh := sub_pos.mpr he
  have hc := log_pos hb
  have hp := mul_pos hh hc
  refine le_min ((div_le_one hp).mpr ?_) ?_
  · have h := pressure_le_line A hb hq (t := q) ⟨le_rfl,he.le⟩
    rw [line] at h
    rcases hq.eq_or_lt with rfl|hq'
    · simpa using h
    rw [div_self hq'.ne'] at h
    simpa only [exactPressure,Renyi.z_one,log_one,zero_div,ciInf_const,mul_zero,add_zero] using h
  have h := pressure_le_line A hb hq (t := 1) ⟨he.le,le_rfl⟩
  simp only [line,div_one,sub_self,zero_mul,zero_add,one_mul] at h
  have h1 := h.trans (exact_le A β⁻¹ he.le hm)
  refine (div_le_div_of_nonneg_right h1 hp.le).trans_eq ?_
  rw [Renyi.H,show q-1 = -(1-q) by ring,neg_div_neg_eq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Astra.Low
