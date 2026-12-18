import Renyi.SqCorr

/-! # The order-two test is independent of the sign of the contraction -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical ENNReal
namespace Astra.Square
open Many (Alphabet Word law)
open Renyi (HasDensityIn radius radius_pos density)
noncomputable section

lemma pr_section {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set (ℝ × ℝ)}
    (hs : MeasurableSet S) :
    (μ.prod μ).real S = ∫ x, μ.real (Prod.mk x ⁻¹' S) ∂μ := by
  rw [← integral_indicator_one hs]
  change (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂μ.prod μ) = _
  rw [integral_prod _
    ((integrable_const (1:ℝ)).indicator hs)]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_indicator_one (hs.preimage (measurable_const.prodMk measurable_id))

lemma corr_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : HasDensityIn μ 2) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → correlation μ r ≤ C*r := by
  have hi := (Renyi.moments_iff hf.1 (by norm_num : (0:ℝ)<2)).mp hf
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] at hi
  refine ⟨4 * ∫ x, density μ x ∂μ,fun r hr => ?_⟩
  let S := {p : ℝ × ℝ | dist p.2 p.1 ≤ r}
  let T := S ∩ {p | density μ p.2 ≤ density μ p.1}
  have hs : MeasurableSet S := measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have ht : MeasurableSet T := hs.inter (measurableSet_le
    ((Renyi.density_meas μ).comp measurable_snd) ((Renyi.density_meas μ).comp measurable_fst))
  have he : (μ.prod μ).real (Prod.swap ⁻¹' T) = (μ.prod μ).real T := by
    rw [measureReal_def,← Measure.map_apply measurable_swap ht,Measure.prod_swap]
    rfl
  have hu : S ⊆ T ∪ (Prod.swap ⁻¹' T) := by
    rintro ⟨x,y⟩ h
    change dist y x ≤ r at h
    rcases le_total (density μ y) (density μ x) with hl|hl
    · exact Or.inl ⟨h,hl⟩
    exact Or.inr ⟨(dist_comm _ _).trans_le h,hl⟩
  have hh : (μ.prod μ).real T ≤ (∫ x, density μ x ∂μ) * (2*r) := by
    rw [pr_section ht,← integral_mul_const]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (hi.mul_const _)
    filter_upwards with x
    have ht' : MeasurableSet (Prod.mk x ⁻¹' T) :=
      ht.preimage (measurable_const.prodMk measurable_id)
    have hl : Prod.mk x ⁻¹' T ⊆ closedBall x r := fun _ h => h.1
    refine (Renyi.density_upper hf.1 ht' (measure_ne_top_of_subset hl
      (measure_closedBall_lt_top).ne) (t := density μ x) (fun _ h => h.2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Renyi.density_nn μ x)
    exact (measureReal_mono hl (measure_closedBall_lt_top).ne).trans_eq
      (Real.volume_real_closedBall hr.le)
  have eq : correlation μ r = (μ.prod μ).real S := (pr_section hs).symm
  rw [eq]
  refine ((measureReal_mono hu).trans (measureReal_union_le _ _)).trans ?_
  rw [he]
  linarith

variable {α : Type} [Fintype α] (A : Alphabet α) {a l : ℝ}

def paritySwap (α : Type) (n : ℕ) : (Word α n × Word α n) ≃ (Word α n × Word α n) where
  toFun w := (fun i => if Even i.val then w.1 i else w.2 i,
    fun i => if Even i.val then w.2 i else w.1 i)
  invFun w := (fun i => if Even i.val then w.1 i else w.2 i,
    fun i => if Even i.val then w.2 i else w.1 i)
  left_inv w := Prod.ext (funext fun i => by by_cases h : Even i.val <;> simp [h])
    (funext fun i => by by_cases h : Even i.val <;> simp [h])
  right_inv w := Prod.ext (funext fun i => by by_cases h : Even i.val <;> simp [h])
    (funext fun i => by by_cases h : Even i.val <;> simp [h])

lemma collision_neg (l : ℝ) (n : ℕ) (r : ℝ) :
    collision A (-l) n r = collision A l n r := by
  unfold collision Law.pr Law.E
  rw [← (paritySwap α n).sum_comp]
  apply sum_congr rfl
  intro w _
  have hw : (pairLaw A n).w (paritySwap α n w) = (pairLaw A n).w w := by
    simp only [pairLaw,Law.prod,wordLaw,Law.iid_w,← prod_mul_distrib,
      paritySwap,Equiv.coe_fn_mk]
    apply prod_congr rfl
    intro i _
    split
    · rfl
    exact mul_comm _ _
  have hd : difVal A (-l) n (paritySwap α n w) = difVal A l n w := by
    simp only [difVal,Many.val,Many.term,← sum_sub_distrib,paritySwap,Equiv.coe_fn_mk]
    apply sum_congr rfl
    intro i _
    split
    · rename_i h
      rw [h.neg_pow]
    · rename_i h
      rw [(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  simp only [hw,hd]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma signed_square (ha : |l| = a) (h0 : 0 < a) (hu : a < 1)
    (hf : HasDensityIn (law A l) 2) : HasDensityIn (law A (-l)) 2 := by
  obtain ⟨C,hC⟩ := corr_of_density hf
  apply density_of_corr (K := 5*C) (radius_pos h0 hu) (radius_limit h0 hu)
  intro n
  have hr := radius_pos h0 hu n
  refine (corr_sandwich A ((abs_neg l).trans ha) hu n _).2.trans ?_
  rw [collision_neg,show radius a n+2*radius a n = 5*radius a n-2*radius a n by ring]
  exact (corr_sandwich A ha hu n (5*radius a n)).1.trans
    ((hC _ (by positivity)).trans_eq (by ring))

theorem signed_square_iff (h0 : 0 < a) (hu : a < 1) :
    HasDensityIn (law A (-a)) 2 ↔ HasDensityIn (law A a) 2 := by
  refine ⟨fun hf => ?_,signed_square A (abs_of_pos h0) h0 hu⟩
  simpa only [neg_neg] using signed_square A ((abs_neg a).trans (abs_of_pos h0)) h0 hu hf

end
end Astra.Square
#print axioms Astra.Square.signed_square_iff
