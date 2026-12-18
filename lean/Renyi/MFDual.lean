import Renyi.MFLevel

/-! # A duality criterion for the Hausdorff dimension of a level set -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

/-- A second probability law with typical mass exponents in the opposite direction. -/
def Witness (μ : Measure ℝ) (a b : ℝ) : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ Frostman ρ b ∧
    ∀ᵐ x ∂ρ, ∀ c : ℝ, a < c → ∀ᶠ r in 𝓝[>] (0:ℝ), r^c ≤ μ.real (closedBall x r)

variable {μ ρ : Measure ℝ} [IsProbabilityMeasure μ] {x a b q d : ℝ}

lemma positive_balls (h : ∀ c : ℝ, a < c → ∀ᶠ r in 𝓝[>] (0:ℝ),
    r^c ≤ μ.real (closedBall x r)) (r : ℝ) (hr : 0 < r) : 0 < μ.real (closedBall x r) := by
  obtain ⟨t,ht,ht',h₀⟩ := ((h (a+1) (by linarith)).and
    ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_mem_nhdsWithin (s := Set.Ioi 0)))).exists
  exact (rpow_pos_of_pos h₀ _).trans_le
    (ht.trans (measureReal_mono (closedBall_subset_closedBall ht'.le)))

lemma level_of_bounds (h : ∀ c : ℝ, a < c → ∀ᶠ r in 𝓝[>] (0:ℝ),
    r^c ≤ μ.real (closedBall x r))
    (h' : ∀ n : ℕ, x ∉ heavy μ (a-1/((n:ℝ)+1))) : x ∈ level μ a := by
  have hp := positive_balls h
  refine ⟨hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro c hc
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
    exact lower_log (not_not.mp (h' n)) hp (by linarith : c < a-1/((n:ℝ)+1))
  intro c hc
  obtain ⟨e,he,he'⟩ := exists_between hc
  filter_upwards [h e he,eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr0 hr1
  have hn := log_neg hr0 hr1
  have hu := log_le_log (rpow_pos_of_pos hr0 e) hr
  rw [Real.log_rpow hr0] at hu
  rw [div_lt_iff_of_neg hn]
  exact (mul_lt_mul_of_neg_right he' hn).trans_le hu

variable [IsProbabilityMeasure ρ]

lemma typical_of_witness (hm : Low.Thick μ) (hq : 0 < q) (hd : HasLqDimension μ q d)
    (he : a*q+(1-q)*d ≤ b) (hb : 0 < b) (hf : Frostman ρ b)
    (hu : ∀ᵐ x ∂ρ, ∀ c : ℝ, a < c → ∀ᶠ r in 𝓝[>] (0:ℝ),
      r^c ≤ μ.real (closedBall x r)) :
    ∀ᵐ x ∂ρ, x ∈ level μ a := by
  have hv : ∀ᵐ x ∂ρ, ∀ n : ℕ, x ∉ heavy μ (a-1/((n:ℝ)+1)) := by
    rw [ae_all_iff]
    intro n
    have he' : (a-1/((n:ℝ)+1))*q+(1-q)*d < b := by
      linarith [mul_pos (by positivity : 0 < 1/((n:ℝ)+1)) hq]
    have hz := hf.null ((dim_heavy hm hq.le hd _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hb).mpr he'))
    exact ae_iff.mpr (by simpa using hz)
  filter_upwards [hu,hv] with x hx hx' using level_of_bounds hx hx'

theorem Witness.lower (hw : Witness μ a b) (hm : Low.Thick μ) (hq : 0 < q)
    (hd : HasLqDimension μ q d) (he : a*q+(1-q)*d ≤ b) :
    ENNReal.ofReal b ≤ dimH (level μ a) := by
  rcases le_or_gt b 0 with hb | hb
  · simp [ENNReal.ofReal_of_nonpos hb]
  obtain ⟨τ,hi,hf,hu⟩ := hw
  have ht := typical_of_witness hm hq hd he hb hf hu
  apply hf.lower
  have hh : τ Set.univ ≤ τ (level μ a) := by
    apply measure_mono_ae
    filter_upwards [ht] with x hx using fun _ => hx
  rw [measure_univ] at hh
  exact (zero_lt_one.trans_le hh).ne'

theorem Witness.exact (hw : Witness μ a b) (hm : Low.Thick μ) (hq : 0 < q)
    (hd : HasLqDimension μ q d) (he : a*q+(1-q)*d = b) :
    dimH (level μ a) = ENNReal.ofReal b :=
  le_antisymm ((dim_level_le hm hq.le hd a).trans_eq (congrArg _ he)) (hw.lower hm hq hd he.le)

end
end Astra.Multifractal
