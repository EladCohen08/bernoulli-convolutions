import Renyi.NBall
import Renyi.NZoom

/-! # A lower bound for the moment exponent using a single cut -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val)
noncomputable section
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q d r a t b : ℝ}

lemma dimension_domination (hq : 1 < q) (h : HasLqDimension ν q d)
    (hr : 0 < r) (hu : r < 1) (ht : 0 < t)
    (hc : ∀ n : ℕ, moment μ q (r^n) ≤ exp (a*n)*moment ν q (t*r^n))
    (hb : b < (q-1)*d - a / (-log r)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), b < log (moment μ q s) / log s := by
  have hr' := neg_pos.mpr (log_neg hr hu)
  have hy : Tendsto (fun n : ℕ => -log (r^n) / n) atTop (𝓝 (-log r)) := by
    simpa only [one_mul] using scale_decay hr one_pos
  have hx : Tendsto (fun n : ℕ => -log (exp (a*n)*moment ν q (t*r^n)) / n)
      atTop (𝓝 ((q-1)*d*(-log r) - a)) := by
    refine ((((h.scale ht).comp (zoom_pos hr hu)).mul hy).sub_const a).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := moment_pos ν hq (mul_pos ht (pow_pos hr n))
    have hn' := log_neg (pow_pos hr n) (pow_lt_one₀ hr.le hu hn.ne')
    simp only [Function.comp_apply,log_mul (exp_pos _).ne' hp.ne',log_exp]
    rw [← mul_div_assoc,mul_neg,div_mul_cancel₀ _ hn'.ne]
    field_simp
    ring
  refine zoom_lower (pow_pos hr) (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hu)
    (moment_mono μ hq) (fun _ => moment_pos μ hq) (moment_one μ hq) hc hx hy hr' ?_
  rwa [sub_div,mul_div_cancel_right₀ _ hr'.ne']

namespace Path
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l D K : ℝ} {m : ℕ}
    (U : Path T l α) {P : Measure Ω} [IsProbabilityMeasure P]

lemma lower_one_cut (hq : 1 < q) (hm : 0 < m) (hD : 0 < D)
    (hd : U.code.Decoupled P m D) (hK : 0 < K)
    (hk : Many.ListBound U.A l (val U.A m l) K)
    (hb : b < (q-1)*min 1 ((U.code.R P q m - log 2/(q-1) - log K)/(m*(-log l)))
      - q*log (2*D)/(m*(-log l))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), b < log (moment (U.image P) q r) / log r := by
  obtain ⟨C⟩ := grouping U.A l hm
  obtain ⟨R,hr,h1,h2⟩ := U.positive_block P m hq
  let B := Low.reweight C hr
  have hu := pow_lt_one₀ U.pos.le U.lt hm.ne'
  have hl := pow_pos U.pos m
  have hh := signed_dimension B hl.ne' (by rwa [abs_of_pos hl]) hq
  rw [abs_of_pos hl,log_inv] at hh
  have he : reference C hr = (Many.law B (l^m)).map (fun x => C.c / (1-l^m) + C.b*x) := by
    rw [Many.law,Measure.map_map (by fun_prop) (Many.measurable_series _ _)]
    rfl
  have hh' := affine_dimension (C.c / (1-l^m)) C.pos hq hh
  rw [← he] at hh'
  refine dimension_domination hq hh' hl hu (add_pos (U.stretch_pos C hm) (width_pos C hu))
    (U.moment_cmp C hr hm hD hd h1 hq) ?_
  rw [show -log (l^m) = m*(-log l) by rw [log_pow,mul_neg]]
  refine hb.trans_le (sub_le_sub ?_ le_rfl)
  have h0 : 0 < (m:ℝ)*(-log l) := mul_pos (Nat.cast_pos.mpr hm) (neg_pos.mpr (log_neg U.pos U.lt))
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl (div_le_div_of_nonneg_right
    (le_trans ?_ (reweight_rate C hr U.pos hK hk hq)) h0.le)) (sub_nonneg.mpr hq.le)
  have hp : 0 < en R (val U.A m l) q := by
    rw [← reweight_energy C hr hq]
    exact Renyi.z_pos ..
  have hl' := log_le_log hp h2
  rw [log_mul (by norm_num) (U.code.zpos P q m).ne'] at hl'
  unfold Code.R
  rw [← sub_div]
  exact sub_le_sub (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hq.le)) le_rfl

end Path
end
end Astra.Stationary
