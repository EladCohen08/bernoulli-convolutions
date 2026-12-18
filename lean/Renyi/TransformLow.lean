import Renyi.Harmonic

/-! # The change of order in the entropy transform below one -/
open Real Filter Topology
open scoped Classical ENNReal
namespace Astra.RandomSeries
open Many (Alphabet)
open Low
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {q l : ℝ}

/-- Below order one the discrete entropy rate is the exact log moment
rate divided by the positive number 1-q. -/
lemma low_rate (l : ℝ) (hu : q < 1) :
    Renyi.h A l q = exactPressure A l q / (1-q) := by
  let f := fun n : ℕ => log (Renyi.Z A l q (n+1)) / ((n:ℝ)+1)
  have hf (n) : 0 ≤ f n := div_nonneg (exact_nonneg A l hu.le _) (by positivity)
  have hp := sub_pos.mpr hu
  rw [div_eq_inv_mul,exactPressure,← scale_inf f hf (inv_pos.mpr hp),Renyi.h]
  apply iInf_congr
  intro n
  rw [Renyi.H,show q-1 = -(1-q) by ring,neg_div_neg_eq]
  unfold f
  ring

lemma low_limit (l : ℝ) (hu : q < 1) :
    Tendsto (fun n : ℕ => Renyi.H A l q n / n) atTop (𝓝 (Renyi.h A l q)) := by
  rw [low_rate A l hu]
  refine ((exact_limit A l hu.le).div_const (1-q)).congr fun n => ?_
  rw [Renyi.H,show q-1 = -(1-q) by ring,neg_div_neg_eq]
  ring

variable {h : ℝ≥0∞ → ℝ} (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q) (he : q < 1)
    (hh : ∀ s : ℝ, 0 ≤ s → s < 1 → h (ENNReal.ofReal s) = Renyi.h A l s)

include hl hu hq he hh in
lemma harmonic_term (u : ℝ) (hp : 0 ≤ u) :
    1-u + u*(h (harmonic (ENNReal.ofReal q) u) / log |l|⁻¹) =
      ((1-q)*log |l|⁻¹)⁻¹ * ((1-(q+(1-q)*u))*log |l|⁻¹ +
        (q+(1-q)*u)*exactPressure A l (q/(q+(1-q)*u))) := by
  have hc := log_pos ((one_lt_inv₀ (abs_pos.mpr hl)).mpr hu)
  have h1 := sub_pos.mpr he
  rcases hp.eq_or_lt with rfl|hp'
  · have hz : q * exactPressure A l (q/q) = 0 := by
      rcases hq.eq_or_lt with rfl|hq'
      · exact zero_mul _
      rw [div_self hq'.ne']
      simp only [exactPressure,Renyi.z_one,log_one,zero_div,ciInf_const,mul_zero]
    rw [zero_mul,add_zero,mul_zero,add_zero,hz,add_zero,inv_mul_cancel₀ (by positivity),sub_zero]
  have hs := harmonic_below hq he hp'
  rw [harmonic_finite hq hp',hh _ hs.1 hs.2,low_rate A l hs.2]
  have ht := add_pos_of_nonneg_of_pos hq (mul_pos h1 hp')
  rw [show 1-q/(q+(1-q)*u) = (1-q)*u/(q+(1-q)*u) by field_simp; ring,
    div_div_eq_mul_div,inv_mul_eq_div]
  generalize log |l|⁻¹ = c at hc ⊢
  field_simp
  ring

include hl hu hq he hh in
theorem transform_low :
    transform h (log |l|⁻¹) (ENNReal.ofReal q) = lowDim A l q := by
  have hc := log_pos ((one_lt_inv₀ (abs_pos.mpr hl)).mpr hu)
  have h1 := sub_pos.mpr he
  have : Nonempty (Set.Icc q 1) := ⟨⟨1,he.le,le_rfl⟩⟩
  rw [lowDim,div_eq_inv_mul,envelope,← scale_inf _ (envelope_nn A hl hu hq)
    (inv_pos.mpr (mul_pos h1 hc)),transform,iInf,iInf]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨u,h0,h2⟩,rfl⟩
    refine ⟨⟨q+(1-q)*u,le_add_of_nonneg_right (mul_nonneg h1.le h0),?_⟩,?_⟩
    · linarith only [mul_le_of_le_one_right h1.le h2]
    exact (harmonic_term A hl hu hq he hh u h0).symm
  rintro ⟨⟨t,h0,h2⟩,rfl⟩
  have h3 := div_nonneg (sub_nonneg.mpr h0) h1.le
  refine ⟨⟨(t-q)/(1-q),h3,(div_le_one h1).mpr (by linarith)⟩,?_⟩
  have e := harmonic_term A hl hu hq he hh _ h3
  rw [mul_div_cancel₀ _ h1.ne',add_sub_cancel] at e
  exact e

end
end Astra.RandomSeries
