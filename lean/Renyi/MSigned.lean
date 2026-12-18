import Renyi.MPositiveReal

/-! # The pointwise formula for signed real contractions -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω}
    {d : Ω → ℝ} {l : ℝ}

def pair (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ) (x : Ω) := d x + l*d (T x)

omit [MeasurableSpace Ω] in
lemma pair_finite (hf : (Set.range d).Finite) (T : Ω → Ω) (l : ℝ) :
    (Set.range (pair T d l)).Finite := by
  refine ((hf.prod hf).image (fun y => y.1+l*y.2)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨(d x,d (T x)),⟨Set.mem_range_self _,Set.mem_range_self _⟩,rfl⟩

omit [MeasurableSpace Ω] in
lemma pair_observation (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ) (n : ℕ) (x : Ω) :
    observation (T^[2]) (pair T d l) (l^2) n x = observation T d l (2*n) x := by
  unfold observation
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih,pair,← Function.iterate_mul,Function.iterate_succ_apply',pow_succ,pow_mul]
    ring

lemma pair_information (P : Measure Ω) (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ) (n : ℕ) (x : Ω) :
    information P (T^[2]) (pair T d l) (l^2) n x = 2 * information P T d l (2*n) x := by
  simp only [information,pair_observation,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma double_top : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id

omit [MeasurableSpace Ω] in
lemma pair_project (T : Ω → Ω) (hf : (Set.range d).Finite) (hu : |l| < 1) :
    project (T^[2]) (pair T d l) (l^2) = project T d l := by
  have hl : |l^2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  funext x
  have h := (series_summable (pair_finite hf T l) hl (T^[2]) x).hasSum.tendsto_sum_nat
  have h' := (series_summable hf hu T x).hasSum.tendsto_sum_nat.comp double_top
  exact tendsto_nhds_unique h (h'.congr fun n => (pair_observation T d l n x).symm)

variable [IsProbabilityMeasure P]

/-- Exact information per digit predicts the dimension at almost every sample,
including in the presence of dependence and arbitrary exact coincidences. -/
theorem pointwise (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1) :
    PointwiseFormula P T d l := by
  have hp : 0 < l^2 := sq_pos_of_ne_zero hl
  have h2 : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  have hm : Measurable (pair T d l) := hd.add (measurable_const.mul (hd.comp hT.measurable))
  have hi := information_limit hT hd hf hl
  have hq := positive_local (hT.iterate 2) hm (pair_finite hf T l) hp h2
  filter_upwards [hi,hq] with x hx hy
  refine ⟨hx,?_⟩
  have hr : pointRate P (T^[2]) (pair T d l) (l^2) x = 2 * pointRate P T d l x :=
    (((hx.comp double_top).const_mul 2).congr fun n => (pair_information P T d l n x).symm).liminf_eq
  have he : -log (l^2) = 2*(-log |l|) := by rw [← sq_abs,log_pow]; push_cast; ring
  unfold distribution at hy ⊢
  rw [pair_project T hf hu,hr,he,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hy
  exact hy

end
end Astra.Stationary
#print axioms Astra.Stationary.pointwise
