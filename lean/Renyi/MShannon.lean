import Renyi.MRemove

/-! # Pointwise information for concatenated observations of a stationary source

The observation need not distinguish individual words. Exact coincidences
are retained. No ergodicity, mixing or independence hypothesis is imposed.
-/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    {P : Measure Ω} [IsProbabilityMeasure P] {b c : ℝ}

lemma regular_upper (hT : MeasurePreserving T P P) (hb : 0 < b) (hbc : b < c) :
    ∀ᵐ x ∂P, C.localRate P x < b → ∀ᶠ n in atTop, C.info P n x ≤ c := by
  obtain ⟨a,h1,h2⟩ := exists_between hbc
  obtain ⟨L,hL,hs⟩ := choose_length h1
  let δ := (c-a)/C.penalty/2
  have hd : 0 < δ := half_pos (div_pos (sub_pos.mpr h2) C.penalty_pos)
  have he : a + C.penalty * δ < c := by
    unfold δ
    rw [← mul_div_assoc,mul_div_cancel₀ _ C.penalty_pos.ne']
    linarith
  let A := {x | C.localRate P x < b}
  have hm : MeasurableSet A := measurableSet_lt (C.localRate_meas P) measurable_const
  refine sparse_visits (G := fun x => ∀ᶠ n in atTop, C.info P n x ≤ c)
    hd hT hm ?_ (C.bad_meas P b L) ?_ (fun _ => 1) ?_
  · filter_upwards [C.rate_shift hT] with x hx hv m
    exact (hx m).trans_lt hv
  · filter_upwards [C.regular_ae P] with x hx hv
    obtain ⟨n,hn,hn'⟩ := C.common_often P hx hv L
    filter_upwards [eventually_ge_atTop n] with M hM
    exact fun h => h n (mem_Icc.mpr ⟨hn,hM⟩) hn'
  filter_upwards [eventually_ge_atTop L] with M hM
  filter_upwards [C.paths_bc P (hb.trans h1).le hL hs M hM he] with x hx _ hy
  exact hx hy

/-- A pointwise entropy theorem for finite labels with deterministic
concatenation and suffix recovery. -/
theorem information_limit (hT : MeasurePreserving T P P) :
    ∀ᵐ x ∂P, Tendsto (fun n => C.info P n x) atTop (𝓝 (C.localRate P x)) := by
  have hh : ∀ᵐ x ∂P, ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → C.localRate P x < a →
      ∀ᶠ n in atTop, C.info P n x ≤ b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases h : 0 < (a:ℝ) ∧ (a:ℝ) < b
    · exact (C.regular_upper hT h.1 h.2).mono (fun _ hx _ _ => hx)
    exact ae_of_all P fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  filter_upwards [hh,C.regular_ae P] with x hx hr
  refine tendsto_order.mpr ⟨fun _ h => eventually_lt_of_lt_liminf h (C.lower_bound P x),?_⟩
  intro b hb
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hb
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn hv
  filter_upwards [hx w v ((C.localRate_nn P hr).trans_lt hw) hw' hw] with n hn
  exact hn.trans_lt hv'

end
end Astra.Stationary.Code
#print axioms Astra.Stationary.Code.information_limit
