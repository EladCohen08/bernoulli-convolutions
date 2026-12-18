import Renyi.MWindow

/-! # The projected local dimension is bounded below by the information rate -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary.Path
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} [IsProbabilityMeasure P]

lemma lower_rational (hT : MeasurePreserving T P P) (d b c : ℝ) :
    ∀ᵐ x ∂P, b < U.code.localRate P x → U.code.localRate P x < c → 0 < c →
      d*(-log l)+5*(c-b) < min b (-log l) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), d < Low.exponent (U.image P) r (U.project x) := by
  by_cases hw : b < c ∧ 0 < c ∧ d*(-log l)+5*(c-b) < min b (-log l)
  · let s := (min b (-log l)-d*(-log l))/5
    let a := d*(-log l)+s/2
    have hs : 0 < s := by unfold s; linarith [hw.1,hw.2.2]
    have h1 : c < b+s := by unfold s; linarith [hw.2.2]
    have h2 : a+4*s < min b (-log l) := by unfold a s; unfold s at hs; linarith
    have hd : d < a/(-log l) := (lt_div_iff₀ (neg_pos.mpr (log_neg U.pos U.lt))).mpr
      (by unfold a; linarith)
    filter_upwards [U.in_window hT hw.2.1.le hs h1 (lt_min_iff.mp h2).1 (lt_min_iff.mp h2).2 hd]
      with x hx h h' _ _
    exact hx h' h
  exact ae_of_all _ fun _ h h' hc hd => (hw ⟨h.trans h',hc,hd⟩).elim

theorem local_lower (hT : MeasurePreserving T P P) :
    ∀ᵐ x ∂P, ∀ e : ℝ, e < min 1 (U.code.localRate P x / (-log l)) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), e < Low.exponent (U.image P) r (U.project x) := by
  filter_upwards [ae_all_iff.mpr (fun d : ℚ => ae_all_iff.mpr fun b : ℚ =>
    ae_all_iff.mpr fun c : ℚ => U.lower_rational hT d b c),U.code.regular_ae P] with x hx hr e he
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn he
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd'
  let h := U.code.localRate P x
  let χ := -log l
  have hp : 0 < χ := neg_pos.mpr (log_neg U.pos U.lt)
  have hu : (d:ℝ)*χ < χ := mul_lt_of_lt_one_left hp hd1
  have hv : (d:ℝ)*χ < h := (lt_div_iff₀ hp).mp hd2
  let ε := (min h χ - (d:ℝ)*χ)/12
  have he' : 0 < ε := div_pos (sub_pos.mpr (lt_min hv hu)) (by norm_num)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show h-ε < h by linarith)
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (show h < h+ε by linarith)
  have hz : (d:ℝ)*χ+5*((c:ℝ)-b) < min (b:ℝ) χ := by
    have hm : 12*ε+(d:ℝ)*χ = min h χ := by unfold ε; ring
    exact lt_min (by linarith [min_le_left h χ]) (by linarith [min_le_right h χ])
  filter_upwards [hx d b c hb' hc ((U.code.localRate_nn P hr).trans_lt hc) hz] with r hh
  exact hd.trans hh

end
end Astra.Stationary.Path
