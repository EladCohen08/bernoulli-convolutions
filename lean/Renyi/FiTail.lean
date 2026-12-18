import Renyi.FiSplit
import Renyi.MBorel
import Renyi.YOrder

/-! # Subexponential density at the continuation of a typical expansion -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

lemma tail_density (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (hac : law A l ≪ volume) (ha : 0 < a) :
    ∀ᵐ ω ∂seqLaw A, ∀ᶠ n : ℕ in atTop,
      Renyi.density (law A l) (rest A l n ω) ≤ exp (a*n) := by
  let μ := law A l
  have hf : Renyi.HasDensityIn μ 1 := by
    refine ⟨hac,?_⟩
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable]
    exact Renyi.density_int μ
  obtain ⟨r,hr,he⟩ := Oriented.improve A hl hu le_rfl hf
  have hm := (Renyi.moments_iff hac (zero_lt_one.trans hr)).mp he
  have H := Renyi.tail_little_o (sub_pos.mpr hr).le hm
  have ht : Tendsto (fun n : ℕ => exp (a*n)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  let E := fun n : ℕ => rest A l n ⁻¹' Renyi.high μ (exp (a*n))
  have hb : ∀ᶠ n : ℕ in atTop, (seqLaw A).real (E n) ≤ exp (0+(-(a*(r-1)))*n) := by
    filter_upwards [(H.comp ht).eventually (eventually_lt_nhds zero_lt_one)] with n hn
    have hm' : Measurable (rest A l n) :=
      (Many.measurable_series A l).comp (by fun_prop :
        Measurable (fun (ω : ℕ → α) (i : ℕ) => ω (i+n)))
    rw [zero_add,neg_mul,exp_neg,← one_div,le_div_iff₀' (exp_pos _),measureReal_def,
      show E n = rest A l n ⁻¹' Renyi.high μ (exp (a*n)) from rfl,← Measure.map_apply hm' (Renyi.high_meas _ _),rest_map]
    change exp (a*n)^(r-1) * Renyi.F μ (exp (a*n)) < 1 at hn
    rw [rpow_def_of_pos (exp_pos _),log_exp,show a*n*(r-1) = a*(r-1)*n by ring] at hn
    exact hn.le
  have hh := Stationary.exponential_bc (neg_neg_of_pos (mul_pos ha (sub_pos.mpr hr))) hb
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn using le_of_not_gt hn

end
end Astra.Fibres
