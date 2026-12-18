import Renyi.RVAffine
import Renyi.RVStrong

/-! # From block costs to mass estimates at every sufficiently small radius -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Renyi (radius radius_pos)

/-- An upper estimate for local dimension, with a fixed exponent and no constant. -/
def Access (μ : Measure ℝ) (x c : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), r^c ≤ μ.real (closedBall x r)

variable {μ : Measure ℝ} {x c a l b : ℝ}

lemma interpolate [IsProbabilityMeasure μ] (hl : 0 < l) (hu : l < 1)
    (hc : 0 ≤ c) (ha : a < c*log l⁻¹)
    (he : ∀ᶠ n : ℕ in atTop, exp (-a*n) ≤ μ.real (closedBall x (2*radius l n))) :
    Access μ x c := by
  let R := fun n => 2*radius l n
  have hp (n) : 0 < R n := mul_pos (by norm_num) (radius_pos hl hu n)
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_nhdsWithin_iff.mp (radius_limit hl hu)).1).const_mul 2
  have hm : Antitone R := fun i j hij => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl.le hu.le hij)
      (one_div_nonneg.mpr (sub_nonneg.mpr hu.le))) (by norm_num)
  have he' := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr ha)
  have hb : ∀ᶠ n : ℕ in atTop, (R n)^c ≤ μ.real (closedBall x (R (n+1))) := by
    filter_upwards [he'.eventually (eventually_ge_atTop (c*log (2/(1-l))+a)),
      (tendsto_add_atTop_nat 1).eventually he] with n hn hn'
    apply le_trans _ hn'
    have hpos := sub_pos.mpr hu
    rw [rpow_def_of_pos (hp n),exp_le_exp,Nat.cast_add,Nat.cast_one,
      show R n = 2/(1-l)*l^n by unfold R radius; ring,
      log_mul (by positivity) (by positivity),log_pow]
    rw [log_inv] at hn
    linarith only [hn]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (hp N)).filter_mono nhdsWithin_le_nhds] with r hr hs
  have hx : ∃ k, R k < r := (ht.eventually (eventually_lt_nhds hr)).exists
  have hk : N < Nat.find hx := lt_of_not_ge fun h =>
    (Nat.find_spec hx).not_ge (hs.le.trans (hm h))
  have h2 := le_of_not_gt (Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega))
  have h1 := hN (Nat.find hx-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hx)] at h1
  exact (rpow_le_rpow (le_of_lt hr) h2 hc).trans (h1.trans
    (measureReal_mono (closedBall_subset_closedBall (Nat.find_spec hx).le)))

lemma Access.affine (h : Access μ x a) (k : ℝ) (hb : 0 < b) (hc : a < c) :
    Access (μ.map (fun y => k+b*y)) (k+b*x) c := by
  have ht : Tendsto (fun r : ℝ => r/b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := (0:ℝ)))).div_const b,
      eventually_mem_nhdsWithin.mono fun _ hr => div_pos hr hb⟩
  filter_upwards [shifted_powers hb zero_lt_one hc,ht.eventually h] with r hr hr'
  have hs : (fun y => k+b*y) ⁻¹' closedBall (k+b*x) r = closedBall x (r/b) := by
    ext y
    rw [Set.mem_preimage,mem_closedBall,mem_closedBall,Real.dist_eq,Real.dist_eq,le_div_iff₀' hb]
    simp only [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hb]
  rw [measureReal_def,Measure.map_apply (by fun_prop) measurableSet_closedBall,hs]
  rw [div_one] at hr
  exact hr.trans hr'

end
end Astra.Scenery
