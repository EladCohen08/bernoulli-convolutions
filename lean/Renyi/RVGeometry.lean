import Renyi.RVChoose

/-! # Coding the support and a mass bound that remembers all exact overlaps -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (series first partialSum)
open Renyi (radius)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma image_compact (A : Alphabet α) (hu : |l| < 1) : IsCompact (Set.range (series A l)) := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  apply isCompact_range
  apply continuous_tsum (f := fun n (ω : ℕ → α) => l^n*A.d (ω n)) ?_
    (summable_geometric_of_lt_one (abs_nonneg _) hu)
  · intro n ω
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (A.lo _)]
    exact mul_le_of_le_one_right (by positivity) (A.hi _)
  intro n
  exact continuous_const.mul (continuous_of_discreteTopology.comp (continuous_apply n))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma first_val (A : Alphabet α) (l : ℝ) (n : ℕ) (ω : ℕ → α) :
    val A n l (first n ω) = partialSum A l n ω := by
  rw [partialSum,← Fin.sum_univ_eq_sum_range]
  rfl

lemma cylinder (A : Alphabet α) (hu : |l| < 1) (n : ℕ) (ω : ℕ → α) :
    (wordLaw A n).cell (val A n l) (first n ω) ≤
      (law A l).real (closedBall (series A l ω) (2*radius |l| n)) := by
  apply le_trans _ (corr_crowd A rfl hu n _ ω).1
  rw [sub_self,crowd,Law.cell_eq,first_val]
  apply Law.mono
  intro x
  apply flag_mono
  intro h
  dsimp only at h ⊢
  rw [h,sub_self,abs_zero]

lemma coding (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) :
    (law A l).support = Set.range (series A l) := by
  have hc := (image_compact A hu).isClosed
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hc ?_) ?_
  · change ∀ᵐ x ∂law A l, x ∈ Set.range (series A l)
    exact (ae_map_iff (Many.measurable_series A l).aemeasurable hc.measurableSet).mpr
      (Eventually.of_forall fun ω => Set.mem_range_self ω)
  rintro _ ⟨ω,rfl⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have ht := ((tendsto_nhdsWithin_iff.mp (radius_limit (abs_pos.mpr hl) hu)).1).const_mul 2
  obtain ⟨k,hk⟩ := (ht.eventually (eventually_lt_nhds
    (show (2:ℝ)*0 < r by simpa using hr))).exists
  have he := (Law.cell_pos _ (Free.full_word A k) _ _).trans_le (cylinder A hu k ω)
  exact (ENNReal.toReal_pos_iff.mp he).1.trans_le
    (measure_mono ((closedBall_subset_closedBall hk.le).trans hs))

lemma common_support {B : Alphabet α} (hd : A.d = B.d) (hl : l ≠ 0) (hu : |l| < 1) :
    (law A l).support = (law B l).support := by
  have he : series A l = series B l := by funext ω; simp only [Many.series,hd]
  rw [coding A hl hu,coding B hl hu,he]

end
end Astra.Scenery
