import Renyi.High

/-!
# Moments of the density under its own law

Two general facts used for the self-improvement argument. An L^q density
has a little-o mass tail. A geometric upper bound in the other direction
suffices for L^q membership when the exponent has a strict margin.
-/
open MeasureTheory Real Filter Topology
open scoped ENNReal Classical
namespace Astra.Renyi
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q p b ρ : ℝ}

lemma mem_power_iff (μ : Measure ℝ) (hq : 0 < q) :
    MemLp (density μ) (ENNReal.ofReal q) volume ↔
    Integrable (fun x => density μ x ^ q) := by
  rw [← integrable_norm_rpow_iff (density_meas μ).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hq.le,Real.norm_of_nonneg (density_nn μ _)]

theorem moments_iff (ha : μ ≪ volume) (hq : 0 < q) :
    HasDensityIn μ q ↔ Integrable (fun x => density μ x ^ (q-1)) μ := by
  rw [HasDensityIn, and_iff_right ha,mem_power_iff μ hq,← integrable_rnDeriv_smul_iff ha]
  have he (x : ℝ) : (μ.rnDeriv volume x).toReal • density μ x ^ (q-1) = density μ x ^ q := by
    change density μ x * density μ x ^ (q-1) = _
    rw [mul_comm,← Real.rpow_add_one' (density_nn _ _) (by linarith : q-1+1 ≠ 0),
      sub_add_cancel]
  simp_rw [he]

omit [IsProbabilityMeasure μ] in
theorem tail_little_o (hp : 0 ≤ p) (hi : Integrable (fun x => density μ x ^ p) μ) :
    Tendsto (fun t : ℝ => t^p * F μ t) atTop (𝓝 0) := by
  let g (t : ℝ) := (high μ t).indicator (fun _ => t^p)
  have hm : ∀ᶠ t in atTop, AEStronglyMeasurable (g t) μ :=
    Eventually.of_forall (fun t => (measurable_const.indicator (high_meas μ t)).aestronglyMeasurable)
  have hb : ∀ᶠ t in atTop, ∀ᵐ x ∂μ, ‖g t x‖ ≤ density μ x ^ p := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards with x
    by_cases hx : x ∈ high μ t
    · rw [show g t x = t^p from Set.indicator_of_mem hx _,
        Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
      exact Real.rpow_le_rpow ht (le_of_lt hx) hp
    · rw [show g t x = 0 from Set.indicator_of_notMem hx _,norm_zero]
      exact rpow_nonneg (density_nn _ _) _
  have hx : ∀ᵐ x ∂μ, Tendsto (fun t => g t x) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) := by
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (density μ x)] with t ht
    exact (Set.indicator_of_notMem (show x ∉ high μ t from ht.not_gt) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hb hi hx
  simp only [integral_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  unfold g
  rw [integral_indicator (high_meas _ _),setIntegral_const,
    smul_eq_mul,mul_comm]
  rfl

lemma integral_on_low (hp : 0 ≤ p) {S : Set ℝ} (hs : MeasurableSet S)
    (hb : ∀ x ∈ S, density μ x ≤ b) :
    IntegrableOn (fun x => density μ x ^ p) S μ ∧
      (∫ x in S, ‖density μ x ^ p‖ ∂μ) ≤ b^p * μ.real S := by
  have hm := density_meas μ
  have hj : IntegrableOn (fun _ : ℝ => b^p) S μ := integrableOn_const
  have hh (x : ℝ) (hx : x ∈ S) : ‖density μ x ^ p‖ ≤ b^p := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (density_nn _ _) _)]
    exact rpow_le_rpow (density_nn _ _) (hb x hx) hp
  have hi : IntegrableOn (fun x => density μ x ^ p) S μ :=
    Integrable.mono' hj (by fun_prop) ((ae_restrict_mem hs).mono hh)
  refine ⟨hi,(setIntegral_mono_on hi.norm hj hs hh).trans_eq ?_⟩
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem geometric_moment (hp : 0 ≤ p) (hb : 1 < b) (hρ : 0 ≤ ρ)
    (h : ∀ n : ℕ, F μ (b^n) ≤ ρ^n) (hs : b^p * ρ < 1) :
    Integrable (fun x => density μ x ^ p) μ := by
  let S (n : ℕ) := high μ (b^n) \ high μ (b^(n+1))
  have hB : 0 < b := by linarith
  have hj (n : ℕ) := integral_on_low (μ := μ) (S := S n) (b := b^(n+1)) hp
    ((high_meas _ _).diff (high_meas _ _)) (fun _ hx => le_of_not_gt hx.2)
  have hi : IntegrableOn (fun x => density μ x ^ p) (⋃ n, S n) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm (fun n => (hj n).1)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) ((summable_geometric_of_lt_one (by positivity) hs).mul_left (b^p))
    have ht : μ.real (S n) ≤ ρ^n :=
      (measureReal_mono (Set.sdiff_subset : S n ⊆ high μ (b^n))).trans (h n)
    refine (hj n).2.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast_mul hB.le,mul_comm (_:ℝ) p,Real.rpow_mul_natCast hB.le,
      pow_succ,mul_pow]
    ring
  have h0 := (integral_on_low (μ := μ) (b := 1) hp (high_meas μ 1).compl
    (fun _ hx => le_of_not_gt hx)).1
  apply integrableOn_univ.mp
  refine (h0.union hi).mono_set fun x _ => ?_
  by_cases h1 : 1 < density μ x
  · have he : ∃ n : ℕ, density μ x ≤ b^n := by
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (density μ x) hb
      exact ⟨n,hn.le⟩
    have hn := Nat.find_spec he
    have hn0 : Nat.find he ≠ 0 := by intro h'; rw [h',pow_zero] at hn; linarith
    have hh := Nat.find_min he (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)
    exact Or.inr (Set.mem_iUnion.mpr ⟨Nat.find he - 1,lt_of_not_ge hh,
      show ¬ b^(Nat.find he - 1 + 1) < density μ x by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]; exact hn.not_gt⟩)
  · exact Or.inl h1

end
end Astra.Renyi
#print axioms Astra.Renyi.geometric_moment
