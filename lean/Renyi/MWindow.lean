import Renyi.MScales

/-! # A local dimension lower bound on each narrow information window -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary.Path
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c η s d : ℝ}

lemma support_ae (P : Measure Ω) :
    ∀ᵐ x ∂P, U.project x ∈ (U.image P).support :=
  ae_of_ae_map U.measurable_project.aemeasurable Measure.support_mem_ae

lemma set_parameters (η : ℝ) (hs : c < b+s) (hb : a+4*s < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, 0 < m ∧
      c*m + log 2 + U.code.size*m*δ ≤ (b+s)*m ∧
      ∃ K : ℝ, 0 < K ∧ Many.ListBound U.A l (Many.val U.A m l) K ∧
        (a+4*s)*m < b*m - log (2/η) - log K := by
  obtain ⟨C,t,hC,hk⟩ := Renyi.all_lists U.A U.pos U.lt
  let δ := (b+s-c)/(U.code.size+1)
  have hN : 0 < U.code.size + 1 := add_pos_of_nonneg_of_pos U.code.size_nn one_pos
  have hd : 0 < δ := div_pos (sub_pos.mpr hs) hN
  have hu : c + U.code.size*δ < b+s := by
    have hh : (U.code.size+1)*δ = b+s-c := mul_div_cancel₀ _ hN.ne'
    linarith
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (log 2)).eventually (eventually_lt_nhds (sub_pos.mpr hu)),
    (Renyi.cost_small (log (2/η)+log C) t).eventually (eventually_lt_nhds (sub_pos.mpr hb))]
    with m hm h1 h2
  have hm' := Nat.cast_pos (α := ℝ) |>.mpr hm
  have he1 := (div_lt_iff₀ hm').mp h1
  have he2 := (div_lt_iff₀ hm').mp h2
  refine ⟨hm,by linarith,_,by positivity,hk m hm,?_⟩
  rw [log_mul hC.ne' (by positivity),log_rpow hm']
  linarith

lemma in_window (hT : MeasurePreserving T P P) (hc : 0 ≤ c) (hs : 0 < s) (hbc : c < b+s)
    (hb : a+4*s < b) (ha : a+4*s < -log l) (hd : d < a / (-log l)) :
    ∀ᵐ x ∂P, U.code.localRate P x < c → b < U.code.localRate P x →
      ∀ᶠ r in 𝓝[>] (0:ℝ), d < Low.exponent (U.image P) r (U.project x) := by
  by_cases hz : P (U.code.window P b c) = 0
  · refine ae_iff.mpr (measure_mono_null ?_ hz)
    intro x hx
    exact ⟨Classical.byContradiction fun h => hx (fun _ h' => (h h').elim),
      Classical.byContradiction fun h => hx (fun h' => (h h').elim)⟩
  obtain ⟨η,he,hl⟩ := U.code.common_lower hT hz
  obtain ⟨δ,hδ,hh⟩ := U.set_parameters η hbc hb
  have hA : MeasurableSet {x | U.code.localRate P x < c} :=
    measurableSet_lt (U.code.localRate_meas P) measurable_const
  refine sparse_visits hδ hT hA ?_ (U.missed_meas P c) ?_ (fun m => m) ?_
  · filter_upwards [U.code.rate_shift hT] with x hx hv k
    exact (hx k).trans_lt hv
  · filter_upwards [U.code.common_ae hT c] with x hx hv
    filter_upwards [hx hv] with m hm
    exact fun h => h hm
  filter_upwards [hl,hh] with m hm hs'
  obtain ⟨hm',hv,K,hK,hk,hb'⟩ := hs'
  filter_upwards [U.exclude hm' he hc hs hm hv hK hk ha hb',U.code.light_ae hT b,
    U.support_ae P] with x hx hx' hx'' _ hcnt h
  refine lower_at_scales (pow_pos U.pos m) (pow_lt_one₀ U.pos.le U.lt hm'.ne')
    hx'' ?_ (hx hcnt (hx' h))
  rw [log_pow,← mul_neg, mul_comm (m:ℝ),mul_div_mul_right _ _ (by positivity : (m:ℝ) ≠ 0)]
  exact hd

end
end Astra.Stationary.Path
