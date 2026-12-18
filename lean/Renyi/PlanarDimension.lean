import Renyi.Proximity
import Renyi.Imaginary

/-! # A formula for the Euclidean correlation dimension on the imaginary axis -/
open MeasureTheory Metric Real Filter Topology
open Complex (I)
namespace Astra.Proximity
noncomputable section

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {μ : Measure X} {d C D : ℝ}

omit [BorelSpace X] [SecondCountableTopology X] in
lemma Dimension.scale (h : Dimension μ d) (hc : 0 < C) :
    Tendsto (fun r => log (closeMass μ (C*r)) / log r) (𝓝[>] 0) (𝓝 d) := by
  have ht : Tendsto (fun r => C*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).const_mul C
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hc hr
  have hh := (tendsto_log_nhdsGT_zero.const_div_atBot (log C)).add_const 1
  rw [zero_add] at hh
  have hw := (Tendsto.comp h ht).mul hh
  rw [mul_one] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds),
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hu hl
  have hr' : 0 < r := hr
  have h1 := (log_neg hr' hl).ne
  have h2 := (log_neg (mul_pos hc hr') hu).ne
  dsimp only [Function.comp_apply]
  rw [show log C / log r + 1 = log (C*r) / log r by
    rw [log_mul hc.ne' hr'.ne',add_div,div_self h1]]
  field_simp

lemma log_flip {a b r : ℝ} (hp : 0 < a) (h : a ≤ b) (hr : 0 < r) (hu : r < 1) :
    log b / log r ≤ log a / log r := by
  rw [← neg_div_neg_eq (log b),← neg_div_neg_eq (log a)]
  exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log hp h)) (neg_pos.mpr (log_neg hr hu)).le

theorem Dimension.biLipschitz [IsProbabilityMeasure μ] (h : Dimension μ d)
    {f : X → Y} (hf : Measurable f) (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ x y, dist x y ≤ C * dist (f x) (f y))
    (ho : ∀ x y, dist (f x) (f y) ≤ D * dist x y) :
    Dimension (μ.map f) d := by
  let : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.scale hc) (h.scale (inv_pos.mpr hd)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with r hr hu
    exact log_flip (close_pos _ hr) (mass_map_le μ hf hi hc r) hr hu
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with r hr hu
  rw [inv_mul_eq_div]
  exact log_flip (close_pos _ (div_pos hr hd)) (mass_le_map μ hf ho hd r) hr hu

end
end Astra.Proximity

namespace Astra.Planar
open Proximity
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Many.Alphabet α) {ρ : ℝ}

lemma plane_lip (ρ : ℝ) (x y : ℝ × ℝ) :
    dist (plane ρ x) (plane ρ y) ≤ (1+|ρ|)*dist x y := by
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,plane,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,
    sub_zero,← mul_sub,abs_mul]
  rw [add_mul,one_mul]
  exact add_le_add (le_max_left ..)
    (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg ρ))

lemma plane_inv_lip (h : ρ ≠ 0) (x y : ℝ × ℝ) :
    dist x y ≤ (1+|ρ|⁻¹)*dist (plane ρ x) (plane ρ y) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,dist_eq_norm,add_mul,one_mul]
  have hr := Complex.abs_re_le_norm (plane ρ x - plane ρ y)
  have hi := Complex.abs_im_le_norm (plane ρ x - plane ρ y)
  simp only [Complex.sub_re,Complex.sub_im,plane,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,
    sub_zero,← mul_sub,abs_mul] at hr hi
  refine max_le (hr.trans (le_add_of_nonneg_right (by positivity))) ?_
  refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
  rw [le_inv_mul_iff₀ (abs_pos.mpr h)]
  exact hi

theorem imaginary_dimension (h : ρ ≠ 0) (hu : ρ^2 < 1) (ha : IsAlgebraic ℚ (ρ^2)) :
    Dimension (law A (ρ*I)) (2 * min 1 (Renyi.h A (ρ^2) 2 / log (ρ^2)⁻¹)) := by
  have hb := (one_lt_inv₀ (sq_pos_of_ne_zero h)).mpr hu
  have hd : Dimension (Many.law A (-(ρ^2))) (min 1 (Renyi.h A (ρ^2) 2 / log (ρ^2)⁻¹)) := by
    have hh := Square.correlation_dimension A (l := -(ρ^2))
      (by rw [abs_neg,abs_of_nonneg (sq_nonneg _),inv_inv]) hb ha.inv
    rw [inv_inv] at hh
    exact hh
  rw [imaginary_law A hu,two_mul]
  exact (hd.prod hd).biLipschitz (by unfold plane; fun_prop) (by positivity)
    (by positivity) (plane_inv_lip h) (plane_lip ρ)

end
end Astra.Planar
#print axioms Astra.Planar.imaginary_dimension
