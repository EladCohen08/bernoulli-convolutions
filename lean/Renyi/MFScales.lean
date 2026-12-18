import Renyi.MFProduct

/-! # Pass from the selected blocks to all positive real radii -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
namespace Scheme

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ} (C : Scheme A l a b)

lemma scale_log (hl : 0 < l) (hu : l < 1) (k : ℕ) :
    log (C.scale k) = log (2/(1-l)) - log l⁻¹ * C.start k := by
  have hp := sub_pos.mpr hu
  rw [scale,radius,show 2*(l^C.start k*(1/(1-l))) = 2/(1-l)*l^C.start k by ring,
    log_mul (by positivity) (by positivity),log_pow,log_inv]
  ring

lemma between_scales (hl : 0 < l) (hu : l < 1) {P : ℝ → Prop}
    (he : ∀ᶠ k in atTop, ∀ r : ℝ, C.scale (k+1) ≤ r → r ≤ C.scale k → P r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have ha : Antitone C.scale := antitone_nat_of_succ_le (C.scale_step hl hu)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (C.scale_pos hl hu N)).filter_mono nhdsWithin_le_nhds] with r hr hs
  have hx : ∃ k, C.scale k < r :=
    ((C.scale_limit hl hu).eventually (eventually_lt_nhds hr)).exists
  have hk : N < Nat.find hx := lt_of_not_ge fun h =>
    (Nat.find_spec hx).not_ge (hs.le.trans (ha h))
  have h1 := Nat.find_spec hx
  have h2 := le_of_not_gt (Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega))
  exact hN (Nat.find hx-1) (by omega) r
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hx)]; exact h1.le) h2

lemma continuous_point (hl : 0 < l) (hu : l < 1) : Continuous C.point := by
  have hh : TendstoUniformly C.front C.point atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht := (tendsto_nhdsWithin_iff.mp (radius_limit hl hu)).1.comp C.grows.tendsto_atTop
    filter_upwards [ht.eventually (eventually_lt_nhds hε)] with n hn x
    exact (C.distance hl hu n x).trans_lt hn
  apply hh.continuous
  refine (Eventually.of_forall fun k => ?_).frequently
  unfold front
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i))

lemma full_image (hl : 0 < l) (hu : l < 1) :
    ∀ᵐ x ∂C.projected, x ∈ Set.range C.point := by
  have hs := (isCompact_range (C.continuous_point hl hu)).measurableSet
  exact (ae_map_iff C.measurable_point.aemeasurable hs).mpr
    (ae_of_all _ fun ω => Set.mem_range_self ω)

end Scheme

end
end Astra.Multifractal
