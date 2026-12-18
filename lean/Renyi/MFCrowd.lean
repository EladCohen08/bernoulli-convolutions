import Renyi.MFBlocks

/-! # Small probability of a crowded prefix under a changed alphabet -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law partialSum seqLaw)
open Renyi (radius radius_pos)

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l D a d : ℝ}

lemma crowd_tail_le (hl : 0 < l) (hu : l < 1) (n : ℕ) (t u : ℝ) :
    (wordLaw A n).pr (fun x => u ≤ crowd A l n t (val A n l x)) ≤
      (law A l).real {y | u ≤ (law A l).real (closedBall y (t+2*radius l n))} := by
  let f := fun z => flag (u ≤ crowd A l n t z)
  let E := {y | u ≤ (law A l).real (closedBall y (t+2*radius l n))}
  have hs : MeasurableSet E := measurableSet_le measurable_const
    (Proximity.measurable_mass (law A l) _)
  have he (ω) : crowd A l n t (partialSum A l n ω) ≤
      (law A l).real (closedBall (Many.series A l ω) (t+2*radius l n)) := by
    simpa only [add_sub_cancel_right] using
      (corr_crowd A (abs_of_pos hl) hu n (t+2*radius l n) ω).1
  have hi : Integrable (fun ω => E.indicator (fun _ => (1:ℝ)) (Many.series A l ω)) (seqLaw A) :=
    ((integrable_const _).indicator hs).comp_measurable (Many.measurable_series A l)
  change Many.prefixTest A l n f ≤ (law A l).real E
  rw [← Many.prefix_expectation,← integral_indicator_one hs,Many.law,
    integral_map (Many.measurable_series A l).aemeasurable
      (measurable_one.indicator hs).aestronglyMeasurable]
  apply integral_mono (partial_int A l n _) hi
  intro ω
  change flag _ ≤ flag (u ≤ _)
  exact flag_mono fun h => h.trans (he ω)

def window (l D : ℝ) (n : ℕ) := D*radius l n+2*radius l n

lemma window_pos (hl : 0 < l) (hu : l < 1) (hD : 0 < D) (n : ℕ) : 0 < window l D n := by
  have := radius_pos hl hu n
  unfold window
  positivity

lemma window_limit (hl : 0 < l) (hu : l < 1) (hD : 0 < D) :
    Tendsto (window l D) atTop (𝓝[>] 0) := by
  have ht := (tendsto_nhdsWithin_iff.mp (radius_limit hl hu)).1
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (window_pos hl hu hD)⟩
  simpa only [mul_zero,add_zero] using! (ht.const_mul D).add (ht.const_mul 2)

lemma crowd_tail_small (hl : 0 < l) (hu : l < 1) (hD : 0 < D)
    (hd : d < min 1 (Many.rate A l / log l⁻¹)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (wordLaw A n).pr (fun x =>
      window l D n ^ d ≤ crowd A l n (D*radius l n) (val A n l x)) < δ := by
  have hlu := (abs_of_pos hl).trans_lt hu
  have hc := (Low.signed_nearby A hl.ne' hlu).concentrates (Low.thick_law A hl.ne' hlu)
  rw [abs_of_pos hl] at hc
  obtain ⟨c,hc,he⟩ := hc _ (sub_pos.mpr hd)
  have ht := window_limit hl hu hD
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have hu' : Tendsto (fun n => window l D n ^ c) atTop (𝓝 0) := by
    simpa only [zero_rpow hc.ne'] using ht'.rpow_const (Or.inr hc.le)
  filter_upwards [ht.eventually he,ht'.eventually (eventually_lt_nhds zero_lt_one),
    hu'.eventually (eventually_lt_nhds hδ)] with n hn hn' hn''
  apply (crowd_tail_le A hl hu n (D*radius l n) _).trans_lt
  refine lt_of_le_of_lt (measureReal_mono ?_) (hn.trans_lt hn'')
  intro y hy
  have hw := window_pos hl hu hD n
  have hg := log_le_log (rpow_pos_of_pos hw d) hy
  rw [log_rpow hw] at hg
  have h' := (div_le_iff_of_neg (log_neg hw hn')).mpr hg
  exact le_trans (by linarith! : min 1 (Many.rate A l / log l⁻¹) - d ≤
    -(log ((law A l).real (closedBall y (window l D n))) / log (window l D n) -
      min 1 (Many.rate A l / log l⁻¹))) (neg_le_abs _)

end
end Astra.Multifractal
