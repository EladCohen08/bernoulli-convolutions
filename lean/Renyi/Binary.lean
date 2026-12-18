import Renyi.Letters
import Nonunits

/-! # No common higher integrability at any fixed collision-free algebraic contraction -/
open MeasureTheory Real Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many Density
noncomputable section

variable {p l q : ℝ}

def binary (hp : 0 < p) (hp' : p < 1) : Alphabet Bool where
  p := wt p
  pos := wt_pos hp hp'
  total := by simp [wt]
  d := dig
  lo := dig_nonneg
  hi := dig_le_one
  left := false
  right := true
  zero := rfl
  one := rfl

lemma binary_law (l : ℝ) (hp : 0 < p) (hp' : p < 1) :
    law (binary hp hp') l = bernoulliConv l p := by
  have he : letterLaw (binary hp hp') = bitMeasure p := by
    apply Measure.ext_of_singleton
    intro i
    rw [single,bitMeasure_singleton hp.le hp'.le]
    rfl
  unfold law seqLaw
  rw [he]
  rfl

theorem binary_test (hl : 0 < l) (hu : l < 1) (hp : 0 < p) (hp' : p < 1) (hq : 1 < q)
    (hf : HasDensityIn (bernoulliConv l p) q) :
    p^q + (1-p)^q ≤ l^(q-1) := by
  rw [← binary_law _ hp hp'] at hf
  simpa [binary,wt,add_comm] using letter_test _ hl hu hq hf

/-- Strict gap at the Shannon threshold, at every higher order. -/
theorem jensen_binary (hl : 0 < l) (hp : 0 < p) (hp' : p < 1/2)
    (hq : 1 < q) (he : binEntropy p = log l⁻¹) :
    l^(q-1) < p^q + (1-p)^q := by
  have hp1 : 0 < 1-p := by linarith
  have hd : log p * (q-1) < log (1-p) * (q-1) :=
    mul_lt_mul_of_pos_right (log_lt_log hp (by linarith)) (sub_pos.mpr hq)
  have h := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hd.ne hp hp1
    (by ring)
  simp only [smul_eq_mul] at h
  rw [binEntropy,log_inv,log_inv,log_inv] at he
  have he' : p*(log p * (q-1)) + (1-p)*(log (1-p)*(q-1)) = log l * (q-1) := by
    linear_combination -(q-1) * he
  rw [he',← Real.rpow_def_of_pos hl,← Real.rpow_def_of_pos hp,
    ← Real.rpow_def_of_pos hp1,mul_comm p,mul_comm (1-p),
    ← rpow_add_one hp.ne',← rpow_add_one hp1.ne',sub_add_cancel] at h
  exact h

theorem bad_window (hl : 1/2 < l) (hu : l < 1) (hq : 1 < q) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1/2 ∧ binEntropy a = log l⁻¹ ∧
      ∀ p ∈ Set.Ioo a b, log l⁻¹ < binEntropy p ∧ l^(q-1) < p^q + (1-p)^q := by
  have hl0 : 0 < l := by linarith
  have hc := log_pos ((one_lt_inv₀ hl0).mpr hu)
  have hd : log l⁻¹ < log 2 := log_lt_log (by positivity)
    (by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn (show log l⁻¹ ∈ Set.Icc _ _ by
      rw [binEntropy_zero,binEntropy_two_inv]; exact ⟨hc.le,hd.le⟩)
  have h0 : 0 < a := ha.1.lt_of_ne (by intro e; subst a; rw [binEntropy_zero] at he; linarith)
  have h1 : a < 2⁻¹ := ha.2.lt_of_ne (by intro e; subst a; rw [binEntropy_two_inv] at he; linarith)
  have hj := jensen_binary hl0 h0 (by linarith) hq he
  have hf : ContinuousAt (fun x : ℝ => x^q+(1-x)^q) a :=
    (continuousAt_id.rpow_const (.inr (by linarith))).add
      ((continuousAt_const.sub continuousAt_id).rpow_const (.inr (by linarith)))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (lt_mem_nhds hj))
  refine ⟨a,min (a+ε) (2⁻¹),h0,lt_min (by linarith) h1,by simp [one_div],he,?_⟩
  rintro p ⟨hap,hp⟩
  obtain ⟨hpε,hpb⟩ := lt_min_iff.mp hp
  exact ⟨he ▸ binEntropy_strictMonoOn ha ⟨(h0.trans hap).le,hpb.le⟩ hap,
    hball (y := p) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hap)]; linarith)⟩

def Rough (μ : Measure ℝ) (q : ℝ) : Prop :=
  μ ≪ volume ∧ ¬ MemLp (density μ) (ENNReal.ofReal q) volume

theorem rough_binary (hl : 1/2 < l) (hu : l < 1)
    (ha : IsAlgebraic ℚ l) (hd : NoOverlap l) (hq : 1 < q) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1/2 ∧ binEntropy a = log l⁻¹ ∧
      ∀ p ∈ Set.Ioo a b, Rough (bernoulliConv l p) q := by
  have hl0 : 0 < l := by linarith
  have h2 : l⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith
  obtain ⟨a,b,h0,h1,hb,he,h⟩ := bad_window hl hu hq
  refine ⟨a,b,h0,h1,hb,he,fun p hp => ?_⟩
  have hp0 := h0.trans hp.1
  have hp1 : p < 1 := by linarith [hp.2]
  have hiff := no_overlap_density_iff ((one_lt_inv₀ hl0).mpr hu) h2
    ha.inv (by rwa [inv_inv]) hp0 hp1
  rw [inv_inv] at hiff
  have hac := hiff.mpr (h p hp).1
  exact ⟨hac,fun hf => (h p hp).2.not_ge (binary_test hl0 hu hp0 hp1 hq ⟨hac,hf⟩)⟩

theorem two_thirds (hq : 1 < q) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1/2 ∧ binEntropy a = log (3/2) ∧
      ∀ p ∈ Set.Ioo a b, Rough (bernoulliConv (2/3) p) q := by
  have ha : IsAlgebraic ℚ (2/3:ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (2/3:ℚ)
  have hd : NoOverlap (2/3) := by
    apply noOverlap_of_not_integral
    intro hi
    have ht : IsIntegral ℤ (((2/3:ℚ)):ℝ) := by norm_num; exact hi
    rw [isIntegral_ratCast_iff] at ht
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
    change (z:ℚ) = 2/3 at hz
    have he : 3*z = 2 := by exact_mod_cast (show 3*(z:ℚ) = 2 by rw [hz]; norm_num)
    omega
  simpa only [show (2/3:ℝ)⁻¹ = 3/2 by norm_num] using
    rough_binary (by norm_num) (by norm_num) ha hd hq

end
end Astra.Renyi
#print axioms Astra.Renyi.rough_binary
#print axioms Astra.Renyi.two_thirds
