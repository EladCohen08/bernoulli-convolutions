import Renyi.RVGap

/-! # A uniform exponent bound over the support -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Renyi (radius)
variable {μ : Measure ℝ} {x a : ℝ}
def BoundedCost (μ : Measure ℝ) := ∃ c : ℝ, ∀ x ∈ μ.support, Access μ x c

lemma BoundedCost.affine (h : BoundedCost μ) (k : ℝ) {b : ℝ} (hb : 0 < b) :
    BoundedCost (μ.map (fun x => k+b*x)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+1,?_⟩
  rw [support_affine μ k hb]
  rintro _ ⟨x,hx,rfl⟩
  exact (hc x hx).affine k hb (lt_add_one c)

lemma Access.heavy (h : Access μ x a) : x ∈ Multifractal.heavy μ (a+1) := by
  rintro ⟨C,hC⟩
  obtain ⟨n,hn,hn'⟩ := ((mesh_limit.eventually h).and
    ((tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C))).exists
  apply (hC (Set.mem_range_self n)).not_gt
  refine hn'.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right hn (exp_pos _).le))
  rw [rpow_def_of_pos (mesh_pos _),Multifractal.mesh,log_exp,← exp_add]
  change exp (n:ℝ) ≤ _
  exact le_of_eq (congrArg exp (by ring))

lemma in_support [IsProbabilityMeasure μ] (h : x ∈ level μ a) : x ∈ μ.support := by
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact (ENNReal.toReal_pos_iff.mp (h.1 _ hr)).1.trans_le (measure_mono hs)

lemma BoundedCost.dimension [IsProbabilityMeasure μ] {d : ℝ}
    (h : BoundedCost μ) (hm : Low.Thick μ) (hd : HasLqDimension μ 0 d) :
    dimH μ.support ≤ ENNReal.ofReal d := by
  obtain ⟨c,hc⟩ := h
  have he : μ.support ⊆ heavy μ (c+1) := fun x hx => (hc x hx).heavy
  exact (dimH_mono he).trans (by simpa using dim_heavy hm le_rfl hd (c+1))

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

lemma bounded_normal (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) :
    BoundedCost (law A l) := by
  have hχ := Low.gap_pos hl hu
  have hk := Free.logBudget_nn A
  have h : Free.logBudget A < (Free.logBudget A/log |l|⁻¹+1) * log |l|⁻¹ := by
    rw [add_mul,div_mul_cancel₀ _ hχ.ne',one_mul]
    exact lt_add_of_pos_right _ hχ
  refine ⟨Free.logBudget A/log |l|⁻¹+1,?_⟩
  rw [coding A hl hu]
  rintro _ ⟨ω,rfl⟩
  apply interpolate (abs_pos.mpr hl) hu (by positivity) h
  filter_upwards with n
  have hp := Free.full_word A n (Many.first n ω)
  have he : exp (-Free.logBudget A*n) ≤ (wordLaw A n).w (Many.first n ω) :=
    (le_log_iff_exp_le hp).mp (by linarith only [Free.word_surprise A (Many.first n ω)])
  exact he.trans ((Low.weight_le_cell _ _ _).trans (cylinder A hu n ω))

end
end Astra.Scenery
