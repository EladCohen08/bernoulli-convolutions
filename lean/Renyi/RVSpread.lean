import Renyi.RVGeometry

/-! # An absolutely continuous series charges every positive-length part of its support -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (extend support_bound full_branch)
open Overlap (volume_affine)

def Spread (μ : Measure ℝ) := volume.restrict μ.support ≪ μ

/-- The density-point argument of Many.full_interval needs only a coding at the point. -/
lemma positive_full (A : Alphabet α) {lam : ℝ} (h0 : 0 < lam) (hu : lam < 1)
    (hac : law A lam ≪ volume)
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ x ∂law A lam, x ∈ E) :
    ∀ᵐ x ∂volume, x ∈ (law A lam).support → x ∈ E := by
  let B := 1/(1-lam)
  have hB : 0 < B := one_div_pos.mpr (by linarith)
  let K := {y | |y| ≤ B ∧ ∀ n (u : Word α n), extend A lam n y u ∈ E}
  have hK : 0 < volume K := by
    have hK' : ∀ᵐ y ∂law A lam, y ∈ K :=
      (support_bound A h0 hu).and
        (ae_all_iff.mpr fun n => ae_all_iff.mpr fun u => full_branch A h0 hu hE h n u)
    by_contra! he

    have he' := hac (nonpos_iff_eq_zero.mp he)
    obtain ⟨y,hy,hn⟩ := (hK'.and (ae_iff.mpr (by simpa using he') :
        ∀ᵐ y ∂law A lam, y ∉ K)).exists
    exact hn hy
  let ν := (volume : Measure ℝ).restrict E
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume,
    Measure.rnDeriv_restrict volume volume hE] with x hx he
  intro hxi
  by_contra hno
  have hz : ν.rnDeriv volume x = 0 := he.trans (Set.indicator_of_notMem hno _)
  rw [hz] at hx
  let r (n : ℕ) := 2*B*lam^n
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hu).const_mul (2*B)
    · exact show 0 < 2*B*lam^n by positivity
  have ht := (ENNReal.continuous_const_mul (a := ENNReal.ofReal (4*B)) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (hx.comp hr)
  rw [mul_zero] at ht
  apply hK.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [coding A h0.ne' ((abs_of_pos h0).trans_lt hu)] at hxi
  obtain ⟨ω,rfl⟩ := hxi
  let u := Many.first n ω
  have hey : |val A n lam u - Many.series A lam ω| ≤ lam^n*B := by
    rw [abs_sub_comm,first_val]
    exact signed_error A (abs_of_pos h0) hu n ω
  have hsub : K ⊆ (fun t => val A n lam u + lam^n*t) ⁻¹' (closedBall (Many.series A lam ω) (r n) ∩ E) := by
    rintro t ⟨ht,ht'⟩
    refine ⟨?_,ht' n u⟩
    rw [mem_closedBall,Real.dist_eq,add_sub_right_comm]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (pow_pos h0 n)]
    unfold r
    linarith only [hey,mul_le_mul_of_nonneg_left ht (pow_pos h0 n).le]
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_affine _ (pow_pos h0 _),← Measure.restrict_apply measurableSet_closedBall]
  simp only [Function.comp_apply,Real.volume_closedBall,ν]
  rw [div_eq_mul_inv,mul_left_comm,mul_comm (ENNReal.ofReal (lam^n)⁻¹),← ENNReal.ofReal_inv_of_pos
    (by unfold r; positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold r
  field_simp
  ring

lemma spread_positive (A : Alphabet α) (hl : 0 < l) (hu : l < 1)
    (hac : law A l ≪ volume) : Spread (law A l) := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hm he
  have h : ∀ᵐ x ∂law A l, x ∈ Eᶜ := ae_iff.mpr (by simpa using he)
  have hh := (ae_restrict_iff' Measure.isClosed_support.measurableSet).mpr
    (positive_full A hl hu hac hm.compl h)
  simpa using ae_iff.mp hh

end
end Astra.Scenery
