import Renyi.LNeighbors

/-! # Finite inverse moments at each positive radius -/
open Real Finset Filter Topology MeasureTheory Metric
open scoped Classical ENNReal
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {r s q : ℝ}

/-- A uniform lower bound on ball mass at each fixed positive radius. -/
def Thick (μ : Measure X) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, a ≤ μ.real (closedBall x r)

lemma Thick.integrable (h : Thick μ) (hr : 0 < r) (hq : q ≤ 1) :
    Integrable (fun x => μ.real (closedBall x r) ^ (q-1)) μ := by
  obtain ⟨a,ha,he⟩ := h r hr
  refine Integrable.of_bound ((Proximity.measurable_mass μ r).pow_const _).aestronglyMeasurable
    (a^(q-1)) ?_
  filter_upwards [he] with x hx
  rw [Real.norm_of_nonneg (rpow_nonneg measureReal_nonneg _)]
  exact rpow_le_rpow_of_nonpos ha hx (sub_nonpos.mpr hq)

lemma Thick.one_le (h : Thick μ) (hr : 0 < r) (hq : q ≤ 1) : 1 ≤ moment μ q r := by
  obtain ⟨a,ha,he⟩ := h r hr
  have hi : (∫ _ : X, (1:ℝ) ∂μ) = 1 := by simp
  rw [← hi]
  refine integral_mono_ae (integrable_const _) (h.integrable hr hq) ?_
  filter_upwards [he] with x hx
  simpa only [one_rpow] using
    rpow_le_rpow_of_nonpos (ha.trans_le hx) measureReal_le_one (sub_nonpos.mpr hq)

lemma Thick.anti (h : Thick μ) (hr : 0 < r) (hs : r ≤ s) (hq : q ≤ 1) :
    moment μ q s ≤ moment μ q r := by
  obtain ⟨a,ha,he⟩ := h r hr
  refine integral_mono_ae (h.integrable (hr.trans_le hs) hq) (h.integrable hr hq) ?_
  filter_upwards [he] with x hx
  exact rpow_le_rpow_of_nonpos (ha.trans_le hx)
    (measureReal_mono (closedBall_subset_closedBall hs)) (sub_nonpos.mpr hq)

def reciprocal (μ : Measure X) (q r : ℝ) := if 0 < r then (moment μ q r)⁻¹ else 0

lemma Thick.reciprocal_mono (h : Thick μ) (hq : q ≤ 1) : Monotone (reciprocal μ q) := by
  intro u v huv
  by_cases hu : 0 < u
  · simp only [reciprocal,hu,hu.trans_le huv,↓reduceIte]
    exact inv_anti₀ (zero_lt_one.trans_le (h.one_le (hu.trans_le huv) hq)) (h.anti hu huv hq)
  rw [reciprocal,ite_eq_right hu,reciprocal]
  split
  · rename_i hv; exact inv_nonneg.mpr (zero_le_one.trans (h.one_le hv hq))
  exact le_rfl

variable {α : Type} [Fintype α] (A : Alphabet α) {l : ℝ}

lemma crowd_self {n : ℕ} (x : Word α n) (hr : 0 ≤ r) :
    (wordLaw A n).w x ≤ crowd A l n r (val A n l x) := by
  have h := single_le_sum
    (f := fun y => (wordLaw A n).w y * flag (|val A n l x - val A n l y| ≤ r))
    (fun _ _ => mul_nonneg ((wordLaw A n).pos _) (flag_nonneg _)) (mem_univ x)
  simp only [sub_self,abs_zero,flag_true hr,mul_one] at h
  unfold crowd Law.pr Law.E
  exact h

lemma crowd_partial (n : ℕ) (hr : 0 ≤ r) (ω : ℕ → α) :
    0 < crowd A l n r (Many.partialSum A l n ω) := by
  rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
  exact (Free.full_word A n (Many.first n ω)).trans_le (crowd_self A (l := l) _ hr)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem thick_law (hl : l ≠ 0) (hu : |l| < 1) : Thick (law A l) := by
  intro r hr
  have ht := tendsto_nhdsWithin_iff.mp (radius_limit (abs_pos.mpr hl) hu) |>.1
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < r/2))).exists
  have hw : (univ : Finset (Word α n)).Nonempty := ⟨fun _ => A.left,mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_min_image univ (wordLaw A n).w hw
  refine ⟨_,Free.full_word A n v,?_⟩
  refine (ae_map_iff (Many.measurable_series A l).aemeasurable
    (measurableSet_le measurable_const (Proximity.measurable_mass (law A l) r))).mpr ?_
  filter_upwards with ω
  apply le_trans _ (corr_crowd A rfl hu n r ω).1
  rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
  exact (hv (Many.first n ω) (mem_univ _)).trans (crowd_self A (l := l) _ (by linarith))

end
end Astra.Low
