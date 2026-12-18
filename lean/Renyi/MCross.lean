import Renyi.MShannon
import Renyi.FullSpectrum

/-! # Cross estimates against a reference distribution -/
open Real MeasureTheory Metric Filter Topology
open scoped Classical ENNReal
namespace Astra.Stationary
open Proximity Orders
noncomputable section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r a b : ℝ}

omit [BorelSpace X] in
private lemma section_mass {S : Set (X × X)} (hs : MeasurableSet S) :
    (Q.prod P).real S = ∫ x, P.real (Prod.mk x ⁻¹' S) ∂Q := by
  rw [← integral_indicator_one hs]
  change (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂Q.prod P) = _
  rw [integral_prod _ ((integrable_const (1:ℝ)).indicator hs)]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_indicator_one (hs.preimage (measurable_const.prodMk measurable_id))

lemma mass_test_meas (r a : ℝ) :
    MeasurableSet {x | a ≤ P.real (closedBall x r)} :=
  measurableSet_le measurable_const (measurable_mass P r)

lemma cross_low {S : Set X} (hs : MeasurableSet S) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ x ∈ S, a ≤ P.real (closedBall x r))
    (hl : ∀ x ∈ S, Q.real (closedBall x (2*r)) ≤ b) :
    Q.real S ≤ b/a := by
  let R := {p : X × X | p.1 ∈ S ∧ dist p.2 p.1 ≤ r}
  have hm : MeasurableSet R := (hs.preimage measurable_fst).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have hM : (Q.prod P).real R = (P.prod Q).real (Prod.swap ⁻¹' R) := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_swap hm,Measure.prod_swap]
  rw [le_div_iff₀ ha]
  refine le_trans (b := (Q.prod P).real R) ?_ ?_
  · rw [section_mass P Q hm,← integral_indicator_one hs,← integral_mul_const]
    have hi : Integrable (fun x => P.real (Prod.mk x ⁻¹' R)) Q := by
      refine Integrable.of_bound (measurable_measure_prodMk_left
        (ν := P) hm).ennreal_toReal.aestronglyMeasurable 1 ?_
      exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    refine integral_mono (((integrable_const (μ := Q) (1:ℝ)).indicator hs).mul_const a) hi ?_
    intro x
    change S.indicator (fun _ => (1:ℝ)) x * a ≤ P.real (Prod.mk x ⁻¹' R)
    by_cases h : x ∈ S
    · have he : Prod.mk x ⁻¹' R = closedBall x r := by
        ext y
        exact and_iff_right h
      rw [Set.indicator_of_mem h,one_mul,he]
      exact hh x h
    rw [Set.indicator_of_notMem h,zero_mul]
    exact measureReal_nonneg
  rw [hM,section_mass Q P (hm.preimage measurable_swap)]
  refine le_trans (b := ∫ _ : X, b ∂P) ?_ (by simp)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (integrable_const _)
  filter_upwards with y
  let F := Prod.mk y ⁻¹' (Prod.swap ⁻¹' R)
  change Q.real F ≤ b
  rcases F.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,measureReal_empty]; exact hb.le
  refine (measureReal_mono ?_ (measure_ne_top Q (closedBall x (2*r)))).trans (hl x hx.1)
  intro z hz
  exact (dist_triangle z y x).trans (by rw [two_mul,dist_comm z y]; exact add_le_add hz.2 hx.2)

omit [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure Q] in
lemma moment_two (r : ℝ) : moment Q 2 r = closeMass Q r := by
  simp only [moment,closeMass,show (2:ℝ)-1=1 by norm_num,rpow_one]

lemma cross (r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Q.real {x | a ≤ P.real (closedBall x r)} ≤ b/a + moment Q 2 (2*r)/b := by
  let S := {x | a ≤ P.real (closedBall x r)}
  let T := {x | b ≤ Q.real (closedBall x (2*r))}
  have he : S ⊆ (S ∩ Tᶜ) ∪ T := by
    intro x hx
    exact or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact cross_low P Q ((mass_test_meas P r a).inter (mass_test_meas Q (2*r) b).compl)
      ha hb (fun _ h => h.1) (fun _ h => le_of_not_ge h.2)
  rw [le_div_iff₀ hb,mul_comm,moment_two]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (integrable_mass Q (2*r)) b

end
end Astra.Stationary
