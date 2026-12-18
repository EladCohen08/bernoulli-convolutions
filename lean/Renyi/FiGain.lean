import Renyi.FiUniform

/-! # An explicit multiplicity gain, even below the Shannon threshold -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

lemma mix_lower {F : ℝ → ℝ} {h s χ L : ℝ} (hs : s ≤ χ) (hh : χ < h)
    (h1 : ∀ t, 0 < t → t ≤ 1 → (1-t)*s ≤ F t) (h0 : ∀ t, 0 < t → h-t*L ≤ F t) :
    (h-χ)*(L-s) ≤ (L+optimum F χ 1)*(h-s) := by
  have hhs := sub_pos.mpr (hs.trans_lt hh)
  suffices (h-χ)*(L-s)/(h-s) - L ≤ optimum F χ 1 by
    exact (div_le_iff₀ hhs).mp (by linarith only [this])
  have : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  refine le_ciInf fun t => (le_div_iff₀ t.prop.1).mpr ?_
  rw [one_mul]
  have ha := mul_le_mul_of_nonneg_left (h1 t t.prop.1 t.prop.2) (sub_nonneg.mpr hh.le)
  have hb := mul_le_mul_of_nonneg_left (h0 t t.prop.1) (sub_nonneg.mpr hs)
  field_simp
  linarith only [ha,hb]

/-- Each finite collision forces an exponential gap between the two counts.
The parameter s can be any lower bound for the uniform Shannon rate
that is no greater than the expansion rate. -/
theorem multiplicity_bound (A : Alphabet α) (hl : |l| = β⁻¹) (hb : 1 < β)
    (hh : log β < Low.rates A l 0) {s : ℝ} (hs : s ≤ log β)
    (hs' : s ≤ Many.rate (escort A 0) l) :
    (Low.rates A l 0-log β)*(log (Fintype.card α)-s) ≤
      wordRate A l (log β) * (Low.rates A l 0-s) := by
  let B := escort A 0
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have H := regular_rates B hn hu
  rw [hl,inv_inv] at H
  have he : Low.rates B l 0 = Low.rates A l 0 := escort_zero A l _
  have hm : growth B l (log β) 1 = -firstSlope (metricPressure (Low.rates B l) (log β))*log β :=
    growth_one H (hh.le.trans_eq he.symm)
  have hw : wordRate A l (log β) = log (Fintype.card α) + growth B l (log β) 1 := by
    rw [hm,neg_mul,mul_comm _ (log β),← sub_eq_add_neg]
    rfl
  rw [hw]
  refine mix_lower hs hh ?_ ?_
  · intro t ht ht'
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht')
    have h := H.anti (show t ∈ Set.Ici (0:ℝ) from ht.le) (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one) ht'
    rw [show Many.rate (escort A 0) l = Low.rates B l 1 by simp [Low.rates,B]] at hs'
    simp only [ENNReal.ofReal_one] at h
    exact hs'.trans h
  intro t ht
  rw [← he]
  exact uniform_loss A l ht.le

end
end Astra.Fibres
