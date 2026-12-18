import Renyi.FiSplit

/-! # Volume estimates for lists depending measurably on the projected point -/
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

variable {E : ℝ → Set ℝ} {S : Set ℝ}

lemma volume_inverse (h : u ≠ 0) (v : ℝ) (S : Set ℝ) :
    volume ((fun y => v+u*y) ⁻¹' S) = ENNReal.ofReal |u|⁻¹ * volume S := by
  simp_rw [add_comm v]
  rw [show (fun y => u*y+v) ⁻¹' S = (fun y => u*y) ⁻¹' ((fun y => y+v) ⁻¹' S) from rfl,
    Real.volume_preimage_mul_left h,measure_preimage_add_right,abs_inv]

lemma volume_pre (hl : l ≠ 0) (v : ℝ) (n : ℕ) (S : Set ℝ) :
    volume.real ((fun y => v+l^n*y) ⁻¹' S) = exp (log |l|⁻¹*n) * volume.real S := by
  rw [measureReal_def,volume_inverse (pow_ne_zero n hl),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),abs_pow,← inv_pow,mul_comm (log _),
    exp_nat_mul,exp_log (by positivity)]
  rfl

lemma sum_count (s : Finset ℝ) (E : ℝ → Set ℝ) (x : ℝ) :
    (∑ v ∈ s, (E v).indicator (1 : ℝ → ℝ) x) =
      ((s.filter (fun v => x ∈ E v)).card : ℝ) := by
  simp only [Set.indicator,Pi.one_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma volume_list (s : Finset ℝ) (hs : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hm : ∀ v, MeasurableSet (E v)) (he : ∀ v, E v ⊆ S)
    (hc : ∀ x : ℝ, ((s.filter (fun v => x ∈ E v)).card : ℝ) ≤ b) :
    (∑ v ∈ s, volume.real (E v)) ≤ b * volume.real S := by
  let f (v : ℝ) := (E v).indicator (1 : ℝ → ℝ)
  have hi (v : ℝ) : Integrable (f v) :=
    (integrable_indicator_iff (hm v)).mpr (integrableOn_const (measure_ne_top_of_subset (he v) hf))
  have hj : Integrable (S.indicator (fun _ => b)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf)
  have h : ∀ x, (∑ v ∈ s, f v x) ≤ S.indicator (fun _ => b) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx,sum_count]
      exact hc x
    rw [Set.indicator_of_notMem hx]
    exact le_of_eq (sum_eq_zero fun v _ => Set.indicator_of_notMem (show x ∉ E v from fun h' => hx (he v h')) _)
  have hh := integral_mono (integrable_finsetSum s (fun v _ => hi v)) hj h
  rw [integral_finsetSum s (fun v _ => hi v),integral_indicator hs,setIntegral_const,
    smul_eq_mul,mul_comm] at hh
  simp only [f,integral_indicator_one (hm _)] at hh
  exact hh

end
end Astra.Fibres
