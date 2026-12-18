import Renyi.MFCorner

/-! # Convexity of the observed pressure from normalized ball integrals -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}

lemma logmoment_convex (h : Low.Thick μ) (hr : 0 < r) :
    ConvexOn ℝ (Set.univ : Set ℝ) (fun q => log (moment μ q r)) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ u v hu hv he
  simp only [smul_eq_mul] at he ⊢
  obtain ⟨is,hs⟩ := h.all_moments hr s
  obtain ⟨it,ht⟩ := h.all_moments hr t
  obtain ⟨im,hm⟩ := h.all_moments hr (u*s+v*t)
  let M := moment μ s r ^ u * moment μ t r ^ v
  have hM : 0 < M := by unfold M; positivity
  have hx : moment μ (u*s+v*t) r / M ≤ 1 := by
    let f := fun (q x : ℝ) => μ.real (closedBall x r) ^ (q-1)
    change (∫ x, f (u*s+v*t) x ∂μ) / M ≤ 1
    rw [← integral_div]
    have he' : (∫ x, u*(f s x / moment μ s r) + v*(f t x / moment μ t r) ∂μ) = 1 := by
      rw [integral_add ((is.div_const _).const_mul _) ((it.div_const _).const_mul _),
        integral_const_mul,integral_const_mul,integral_div,integral_div]
      change u*(moment μ s r/moment μ s r)+v*(moment μ t r/moment μ t r) = 1
      rw [div_self hs.ne',div_self ht.ne',mul_one,mul_one,he]
    apply le_trans _ he'.le
    refine integral_mono_ae (im.div_const _) (((is.div_const _).const_mul _).add
      ((it.div_const _).const_mul _)) ?_
    obtain ⟨z,hz,hk⟩ := h _ hr
    filter_upwards [hk] with x hx
    have hp := hz.trans_le hx
    have hh := Real.geom_mean_le_arith_mean2_weighted hu hv
      (show 0 ≤ μ.real (closedBall x r) ^ (s-1) / moment μ s r by positivity)
      (show 0 ≤ μ.real (closedBall x r) ^ (t-1) / moment μ t r by positivity) he
    rw [div_rpow (by positivity) hs.le,div_rpow (by positivity) ht.le,
      div_mul_div_comm,← rpow_mul hp.le,← rpow_mul hp.le,← rpow_add hp,
      show (s-1)*u+(t-1)*v = u*s+v*t-1 by linarith] at hh
    exact hh
  have he' := log_le_log hm ((div_le_one hM).mp hx)
  unfold M at he'
  rwa [log_mul (by positivity) (by positivity),log_rpow hs,log_rpow ht] at he'

theorem moment_convex (h : Low.Thick μ) {D : ℝ → ℝ}
    (hd : ∀ q, 0 ≤ q → HasLqDimension μ q (D q)) :
    ConvexOn ℝ (Set.Ici 0) (fun q => (1-q)*D q) := by
  refine ⟨convex_Ici _,?_⟩
  intro r hr s hs u v hu hv he
  have ht := (convex_Ici (0:ℝ)) hr hs hu hv he
  simp only [smul_eq_mul] at ht ⊢
  refine le_of_tendsto_of_tendsto' (moment_mesh (hd _ ht))
    (((moment_mesh (hd r hr)).const_mul u).add ((moment_mesh (hd s hs)).const_mul v)) ?_
  intro n
  have hu' := (logmoment_convex h (mesh_pos n)).2 (Set.mem_univ r) (Set.mem_univ s) hu hv he
  simp only [smul_eq_mul] at hu'
  simp only [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hu' (by positivity)

lemma support_of_derivative {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {q a : ℝ} (hq : 0 < q) (hd : HasDerivAt f (-a) q) :
    Supports f q a (a*q+f q) := by
  refine ⟨rfl,?_⟩
  intro t ht
  rcases lt_trichotomy t q with h|rfl|h
  · have hh := hf.slope_le_of_hasDerivAt ht.le hq.le h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · exact le_rfl
  have hh := hf.le_slope_of_hasDerivAt hq.le ht.le h hd
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
  linarith

end
end Astra.Multifractal
