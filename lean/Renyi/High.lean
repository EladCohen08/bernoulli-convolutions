import Renyi.Density
import Many.Full

/-!
# Density tails for a self-similar law

Following the stopping-ball idea in Kittle–Kogler (arXiv:2611.17277,
§2), retain the full distribution of large density values. This gives
a multiplicative inequality for the tails at two different levels.
-/
open MeasureTheory Real Finset Metric Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

def high (μ : Measure ℝ) (t : ℝ) := {x | t < density μ x}
/-- Probability, under the law itself, of observing a density above t. -/
def F (μ : Measure ℝ) (t : ℝ) := μ.real (high μ t)

lemma high_meas (μ : Measure ℝ) (t : ℝ) : MeasurableSet (high μ t) :=
  measurableSet_lt measurable_const (density_meas μ)

lemma F_nn (μ : Measure ℝ) (t : ℝ) : 0 ≤ F μ t := measureReal_nonneg

lemma F_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (F μ) :=
  fun _ _ h => measureReal_mono (fun _ hx => h.trans_lt hx)

section Bounds
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} {t : ℝ}

lemma real_le_of_ae {T : Set ℝ} (h : S ≤ᵐ[μ] T) : μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma density_upper (ha : μ ≪ volume) (hs : MeasurableSet S) (hv : volume S ≠ ∞)
    (he : ∀ x ∈ S, density μ x ≤ t) : μ.real S ≤ t * volume.real S := by
  have hi : IntegrableOn (fun _ : ℝ => t) S := integrableOn_const hv
  rw [← Measure.setIntegral_toReal_rnDeriv ha]
  refine le_trans (setIntegral_mono_on (density_int μ).integrableOn hi hs he) ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

lemma density_lower (ha : μ ≪ volume) (hs : MeasurableSet S) (hv : volume S ≠ ∞)
    (he : S ⊆ high μ t) : t * volume.real S ≤ μ.real S := by
  have hi : IntegrableOn (fun _ : ℝ => t) S := integrableOn_const hv
  rw [← Measure.setIntegral_toReal_rnDeriv ha]
  refine le_trans ?_ (setIntegral_mono_on hi (density_int μ).integrableOn hs
    (fun x hx => le_of_lt (he hx)))
  rw [setIntegral_const,smul_eq_mul,mul_comm]

lemma cut (ha : μ ≪ volume) (hs : MeasurableSet S) (hv : volume S ≠ ∞)
    (ht : 0 ≤ t) :
    μ.real S ≤ t * volume.real S + μ.real (S ∩ high μ t) := by
  have h0 : S \ high μ t ⊆ S := Set.sdiff_subset
  have h1 : μ.real (S \ high μ t) ≤ t * volume.real (S \ high μ t) :=
    density_upper ha (hs.diff (high_meas _ _)) (measure_ne_top_of_subset h0 hv)
      (fun _ hx => le_of_not_gt hx.2)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (measureReal_mono h0 hv) ht)
  exact (measureReal_mono (show S ⊆ (S \ high μ t) ∪ (S ∩ high μ t) by
    intro x hx; simp [hx])).trans
    ((measureReal_union_le _ _).trans (add_le_add_left h2 _))

lemma cut_global (ha : μ ≪ volume) (hs : MeasurableSet S) (hv : volume S ≠ ∞)
    (ht : 0 ≤ t) : μ.real S ≤ t * volume.real S + F μ t :=
  (cut ha hs hv ht).trans (add_le_add_right (measureReal_mono Set.inter_subset_right) _)
end Bounds

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l : ℝ}

/-- Stationarity, tested on any measurable subset. -/
lemma pieces (hl : 0 < l) (hu : l < 1) (m : ℕ)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (law A l).real S = ∑ u, (letters A m).wt u *
      (law A l).real ((fun y => val A m l u + l^m*y) ⁻¹' S) := by
  let g := S.indicator (1 : ℝ → ℝ)
  have hg : BM g := by
    refine ⟨measurable_const.indicator hs,1,fun x => ?_⟩
    by_cases hx : x ∈ S <;> simp [g,hx]
  rw [← integral_indicator_one hs,← stationary A hl hu m hg]
  have hi (u : Word α m) : Integrable (fun y => (letters A m).wt u * g (extend A l m y u))
      (law A l) := by
    refine Integrable.const_mul ?_ _
    refine BM.integrable ⟨hg.1.comp ?_,1,fun y => ?_⟩ _
    · unfold Many.extend
      fun_prop
    · simp only [Function.comp_apply,g,Set.indicator]
      split <;> simp
  unfold meanAt
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_const_mul,← integral_indicator_one (hs.preimage (by fun_prop))]
  rfl

end
end Astra.Renyi
#print axioms Astra.Renyi.pieces
