import Renyi.OIntegral

/-! # A two-sided comparison for ball moments at the prefix scale -/
open Real MeasureTheory Metric Finset
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet Word val law partialSum seqLaw)
open Renyi (radius radius_pos)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

def around (l q : ℝ) (n : ℕ) (r : ℝ) :=
  (wordLaw A n).E fun x => crowd A l n r (val A n l x) ^ (q-1)

lemma tip_dist (hb : 1 < β) (n : ℕ) (x y : Word α n) :
    |val A n β⁻¹ x - val A n β⁻¹ y| =
      |tip A β n x - tip A β n y| * (512*radius β⁻¹ n) := by
  have ha := amp_pos hb
  have hu := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  rw [tip,tip,block,block,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (show 0 < β^n by positivity),abs_of_pos ha,amp,radius,inv_pow]
  field_simp

lemma around_lower (hb : 1 < β) (hq : 1 < q) (n : ℕ) :
    coarse A β q n ≤ around A β⁻¹ q n (512*radius β⁻¹ n) := by
  rw [coarse,en_cell _ _ hq]
  apply Law.mono
  intro x
  rw [Law.cell_eq]
  refine rpow_le_rpow (Law.nonneg _ fun _ => flag_nonneg _) (Law.mono _ fun y =>
    flag_mono fun h => ?_) (sub_nonneg.mpr hq.le)
  dsimp only
  rw [tip_dist A hb]
  have hp := radius_pos (show 0 < β⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hb) n
  apply mul_le_of_le_one_left (by positivity)
  change ⌊tip A β n y⌋ = ⌊tip A β n x⌋ at h
  have h1 := Int.floor_le (tip A β n y)
  have h2 := Int.lt_floor_add_one (tip A β n y)
  rw [h] at h1 h2
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (tip A β n x),Int.lt_floor_add_one (tip A β n x)]

lemma around_upper (hb : 1 < β) (hq : 1 < q) (n : ℕ) :
    around A β⁻¹ q n (516*radius β⁻¹ n) ≤ 11^q * coarse A β q n := by
  let f := fun i => near A β n i ^ (q-1)
  refine le_trans (b := (wordLaw A n).E (fun x => f (bin A β n x))) ?_ ?_
  · apply Law.mono
    intro x
    refine rpow_le_rpow (crowd_nn ..) (Law.mono _ fun y => flag_mono fun h => ?_)
      (sub_nonneg.mpr hq.le)
    dsimp only at h ⊢
    rw [tip_dist A hb] at h
    have hp := radius_pos (show 0 < β⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hb) n
    have he : |tip A β n x - tip A β n y| ≤ 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 512*radius β⁻¹ n by positivity)
      linarith
    have hx := abs_le.mp (bin_error A β n x)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [← hist_sum _ _ f]
  refine le_trans (sum_le_sum ?_) (near_budget A β hq n _)
  intro i _
  rw [power_step (near_nn A β n i) hq]
  exact mul_le_mul_of_nonneg_right (hist_near A β n i) (rpow_nonneg (near_nn A β n i) _)

variable [MeasurableSpace α] [MeasurableSingletonClass α] {l a : ℝ}

lemma moment_around (ha : |l| = a) (hu : a < 1) (hq : 1 < q) (n : ℕ) (r : ℝ) :
    around A l q n (r-2*radius a n) ≤ moment (law A l) q r ∧
    moment (law A l) q r ≤ around A l q n (r+2*radius a n) := by
  let g := fun t x => crowd A l n t x ^ (q-1)
  have he (t) : around A l q n t = ∫ ω, g t (partialSum A l n ω) ∂seqLaw A :=
    (Many.prefix_expectation A l n (g t)).symm
  have hi : Integrable (fun ω => (law A l).real (closedBall (Many.series A l ω) r) ^
      (q-1)) (seqLaw A) :=
    (moment_integrable (law A l) hq r).comp_measurable (Many.measurable_series A l)
  have hh : moment (law A l) q r = ∫ ω, (law A l).real
      (closedBall (Many.series A l ω) r) ^ (q-1) ∂seqLaw A :=
    integral_map (Many.measurable_series A l).aemeasurable
      ((ball_meas (law A l) r).ennreal_toReal.pow_const _).aestronglyMeasurable
  rw [he,hh,he]
  exact ⟨integral_mono (partial_int A l n _) hi (fun ω =>
    rpow_le_rpow (crowd_nn ..) (corr_crowd A ha hu n r ω).1 (sub_nonneg.mpr hq.le)),
    integral_mono hi (partial_int A l n _) (fun ω =>
    rpow_le_rpow measureReal_nonneg (corr_crowd A ha hu n r ω).2 (sub_nonneg.mpr hq.le))⟩

lemma sampled_moment (hb : 1 < β) (hq : 1 < q) (n : ℕ) :
    coarse A β q n ≤ moment (law A β⁻¹) q (514*radius β⁻¹ n) ∧
    moment (law A β⁻¹) q (514*radius β⁻¹ n) ≤ 11^q * coarse A β q n := by
  have h := moment_around A (abs_of_pos (by positivity : 0 < β⁻¹))
    (inv_lt_one_of_one_lt₀ hb) hq n (514*radius β⁻¹ n)
  rw [show 514*radius β⁻¹ n - 2*radius β⁻¹ n = 512*radius β⁻¹ n by ring,
      show 514*radius β⁻¹ n + 2*radius β⁻¹ n = 516*radius β⁻¹ n by ring] at h
  exact ⟨(around_lower A hb hq n).trans h.1,h.2.trans (around_upper A hb hq n)⟩

end
end Astra.Orders
