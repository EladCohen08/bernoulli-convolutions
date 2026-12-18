import Renyi.LThickness

/-! # Comparison of inverse ball moments with finite observations -/
open Real Finset MeasureTheory Metric
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val law partialSum seqLaw)
open Renyi (radius radius_pos)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

lemma same_small (hb : 1 < β) (n : ℕ) (x : Word α n) :
    (wordLaw A n).cell (bin A β n) x ≤
      crowd A β⁻¹ n (512*radius β⁻¹ n) (val A n β⁻¹ x) := by
  rw [Law.cell_eq]
  refine Law.mono _ fun y => flag_mono fun h => ?_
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

lemma near_large (hb : 1 < β) (n : ℕ) (x : Word α n) :
    crowd A β⁻¹ n (516*radius β⁻¹ n) (val A n β⁻¹ x) ≤
      near A β n (bin A β n x) := by
  refine Law.mono _ fun y => flag_mono fun h => ?_
  dsimp only at h ⊢
  rw [tip_dist A hb] at h
  have hp := radius_pos (show 0 < β⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hb) n
  have he : |tip A β n x - tip A β n y| ≤ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 512*radius β⁻¹ n by positivity)
    linarith
  have hx := abs_le.mp (bin_error A β n x)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma thick_inv (hb : 1 < β) : Thick (law A β⁻¹) :=
  thick_law A (by positivity) (by simpa only [abs_of_pos (show 0 < β⁻¹ by positivity)] using inv_lt_one_of_one_lt₀ hb)

lemma observed_bounds (hb : 1 < β) (n : ℕ) (F : ℝ → ℝ) (hm : Measurable F)
    (hf : ∀ {x y : ℝ}, 0 < x → x ≤ y → F y ≤ F x)
    (hi : Integrable (fun x => F ((law A β⁻¹).real (closedBall x (514*radius β⁻¹ n))))
      (law A β⁻¹)) :
    (wordLaw A n).E (fun x => F (near A β n (bin A β n x))) ≤
      ∫ x, F ((law A β⁻¹).real (closedBall x (514*radius β⁻¹ n))) ∂law A β⁻¹ ∧
    (∫ x, F ((law A β⁻¹).real (closedBall x (514*radius β⁻¹ n))) ∂law A β⁻¹) ≤
      (wordLaw A n).E (fun x => F ((wordLaw A n).cell (bin A β n) x)) := by
  have hu := inv_lt_one_of_one_lt₀ hb
  have h0 : 0 < β⁻¹ := by positivity
  have hr := radius_pos h0 hu n
  let r := 514*radius β⁻¹ n
  let g := fun t x => F (crowd A β⁻¹ n t x)
  have he (t) : (wordLaw A n).E (fun x => g t (val A n β⁻¹ x)) =
      ∫ ω, g t (partialSum A β⁻¹ n ω) ∂seqLaw A :=
    (Many.prefix_expectation A β⁻¹ n (g t)).symm
  have hh : (∫ x, F ((law A β⁻¹).real (closedBall x r)) ∂law A β⁻¹) =
      ∫ ω, F ((law A β⁻¹).real (closedBall (Many.series A β⁻¹ ω) r)) ∂seqLaw A :=
    integral_map (Many.measurable_series A β⁻¹).aemeasurable
      (hm.comp (Proximity.measurable_mass (law A β⁻¹) r)).aestronglyMeasurable
  have hp := hi.comp_measurable (Many.measurable_series A β⁻¹)
  have hc (ω) := corr_crowd A (abs_of_pos h0) hu n r ω
  simp only [show r-2*radius β⁻¹ n = 512*radius β⁻¹ n by unfold r; ring,
    show r+2*radius β⁻¹ n = 516*radius β⁻¹ n by unfold r; ring] at hc
  rw [hh]
  constructor
  · refine le_trans (b := (wordLaw A n).E (fun x =>
      g (516*radius β⁻¹ n) (val A n β⁻¹ x))) ?_ ?_
    · exact Law.mono _ fun x => hf ((Free.full_word A n x).trans_le
        (crowd_self A _ (by positivity))) (near_large A hb n x)
    rw [he]
    exact integral_mono (partial_int A β⁻¹ n _) hp fun ω =>
      hf ((crowd_partial A n (by positivity) ω).trans_le (hc ω).1) (hc ω).2
  refine le_trans (b := (wordLaw A n).E (fun x =>
    g (512*radius β⁻¹ n) (val A n β⁻¹ x))) ?_ ?_
  · rw [he]
    exact integral_mono hp (partial_int A β⁻¹ n _) fun ω =>
      hf (crowd_partial A n (by positivity) ω) (hc ω).1
  exact Law.mono _ fun x => hf (Law.cell_pos _ (Free.full_word A n) _ _) (same_small A hb n x)

theorem sampled_bounds (hb : 1 < β) (hu : q ≤ 1) (n : ℕ) :
    moment (law A β⁻¹) q (514*radius β⁻¹ n) ≤ coarse A β q n ∧
    (0 < q → coarse A β q n ≤ 2*toll q*moment (law A β⁻¹) q (514*radius β⁻¹ n)) := by
  have hr := radius_pos (by positivity : 0 < β⁻¹) (inv_lt_one_of_one_lt₀ hb) n
  have h := observed_bounds A hb n (fun t => t^(q-1)) (measurable_id.pow_const _)
    (fun hx hh => rpow_le_rpow_of_nonpos hx hh (sub_nonpos.mpr hu))
    ((thick_inv A hb).integrable (by positivity) hu)
  constructor
  · rw [coarse,en_full (Free.full_word A n)]
    exact h.2
  intro hq
  exact (pay_neighbors A β n hq hu).trans
    (mul_le_mul_of_nonneg_left h.1 (mul_nonneg (by norm_num) (toll_pos q).le))

end
end Astra.Low
