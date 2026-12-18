import Renyi.NSigned
import Renyi.PeakStatement
import Renyi.OInfinity

/-! # Passing to the infinite-order endpoint for dependent observations -/
open Real MeasureTheory Filter Topology Metric Finset
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {l q : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Ω → ℝ}

lemma Table.peak_sandwich (A : Table Ω ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hq : 1 < q) :
    -log (⨆ z, A.mass P z) ≤ -log (A.energy P q)/(q-1) ∧
    -log (A.energy P q)/(q-1) ≤ q/(q-1)*(-log (⨆ z, A.mass P z)) := by
  obtain ⟨x,hx⟩ := (A.positive P).exists
  obtain ⟨z,hz,hz'⟩ := A.pool.exists_max_image (A.mass P) ⟨A.read x,A.mem _⟩
  have hp := hx.trans_le (hz' _ (A.mem _))
  have he : (⨆ w, A.mass P w) = A.mass P z := by
    refine le_antisymm (ciSup_le fun w => ?_) (le_ciSup (f := A.mass P)
      ⟨1,by rintro _ ⟨y,rfl⟩; exact measureReal_le_one⟩ z)
    by_cases hw : w ∈ A.pool
    · exact hz' w hw
    have hh : {x | A.read x = w} = ∅ := Set.eq_empty_of_forall_notMem
      fun x he => hw ((show A.read x = w from he) ▸ A.mem x)
    rw [mass,hh,measureReal_empty]
    exact hp.le
  rw [he]
  have ht := sub_pos.mpr hq
  constructor
  · have h1 : A.energy P q ≤ A.mass P z ^ (q-1) := by
      calc
        _ ≤ ∑ w ∈ A.pool, A.mass P w * A.mass P z ^ (q-1) := by
          apply sum_le_sum
          intro w hw
          have ha : 0 ≤ A.mass P w := measureReal_nonneg
          rw [power_step ha hq]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow ha (hz' _ hw) ht.le) ha
        _ = _ := by rw [← sum_mul,A.total P,one_mul]
    have hh := log_le_log (A.epos P q) h1
    rw [log_rpow hp] at hh
    rw [le_div_iff₀ ht]
    linarith
  have h2 : A.mass P z ^ q ≤ A.energy P q :=
    single_le_sum (f := fun x => A.mass P x ^ q) (fun _ _ => rpow_nonneg measureReal_nonneg _) hz
  have hh := log_le_log (rpow_pos_of_pos hp _) h2
  rw [log_rpow hp] at hh
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

lemma peak_comparison (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hq : 1 < q) (n : ℕ) :
    blockEntropy P T d l q n/n / (q/(q-1)) ≤ -log (peak P T d l n)/n ∧
    -log (peak P T d l n)/n ≤ blockEntropy P T d l q n/n := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  obtain ⟨h1,h2⟩ := ((observeCode ht hd hf hl).table n).peak_sandwich P hq
  rw [entropy_R ht hd hf hl hq]
  refine ⟨(div_le_iff₀' (div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq))).mpr ?_,
    div_le_div_of_nonneg_right h1 (by positivity)⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (by positivity)

lemma liminf_middle {f v w : ℕ → ℝ} {a b : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (h : ∀ n, v n ≤ f n ∧ f n ≤ w n) :
    a ≤ liminf f atTop ∧ liminf f atTop ≤ b := by
  have h1 := isBoundedUnder_of_eventually_ge (hv.eventually (eventually_ge_nhds (sub_one_lt _)))
  have h2 := isBoundedUnder_of_eventually_le (hw.eventually (eventually_le_nhds (lt_add_one _)))
  have hl : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of_eventually_ge
    ((hv.eventually (eventually_ge_nhds (sub_one_lt _))).mono fun n hn => hn.trans (h n).1)
  have hh : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of_eventually_le
    ((hw.eventually (eventually_le_nhds (lt_add_one _))).mono fun n hn => (h n).2.trans hn)
  exact ⟨hv.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n => (h n).1) h1
    hh.isCoboundedUnder_ge), (liminf_le_liminf (Eventually.of_forall fun n => (h n).2)
    hl h2.isCoboundedUnder_ge).trans_eq hw.liminf_eq⟩

theorem peaks (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1)
    (hc : LightCuts P T d l) : PeakFormula P T d l := by
  have h := fun q hq => moments ht hd hf hl hu hc (q := q) hq
  have hp (q) (hq : 1 < q) (n : ℕ) := peak_comparison (P := P) ht hd hf hl hq n
  have hb (q) (hq : 1 < q) := liminf_middle ((h q hq).1.div_const (q/(q-1))) (h q hq).1 (hp q hq)
  have hr : Tendsto (rate P T d l) atTop (𝓝 (peakRate P T d l)) := by
    have ht' := ratio_infinity.mul_const (peakRate P T d l)
    rw [one_mul] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with q hq
      exact (hb q hq).2
    filter_upwards [eventually_gt_atTop 1] with q hq
    exact (div_le_iff₀' (div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq))).mp (hb q hq).1
  have : IsProbabilityMeasure (distribution P T d l) := by
    constructor
    rw [distribution,Measure.map_apply (measurable_project ht hd l) MeasurableSet.univ,
      Set.preimage_univ,measure_univ]
  refine ⟨squeeze_orders hr ?_,hr,frostman_of_orders _
    (tendsto_const_nhds.min (hr.div_const (-log |l|))) ?_⟩
  · intro q hq
    exact ⟨_,_,(h q hq).1.div_const _,(h q hq).1,Eventually.of_forall (hp q hq)⟩
  exact fun q hq => (dimension_iff _ hq).mpr (h q hq).2

end
end Astra.Stationary
#print axioms Astra.Stationary.peaks
