import Renyi.MFConvex

/-! # Discrete and observed pressures in units of logarithmic scale -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet)
open RandomSeries

/-- The negative of the usual mass exponent, before geometric overlaps. -/
def discretePressure (h : ℝ≥0∞ → ℝ) (χ q : ℝ) :=
  (1-q)*(h (ENNReal.ofReal q) / χ)

/-- The negative of the mass exponent measured with balls. -/
def metricPressure (h : ℝ≥0∞ → ℝ) (χ q : ℝ) :=
  (1-q)*transform h χ (ENNReal.ofReal q)

/-- The line t ↦ b - a t supports the pressure at q, relative to positive orders. -/
def Supports (P : ℝ → ℝ) (q a b : ℝ) : Prop :=
  a*q + P q = b ∧ ∀ t : ℝ, 0 < t → b ≤ a*t + P t

structure RegularProfile (h : ℝ≥0∞ → ℝ) (χ : ℝ) : Prop where
  pos : 0 < χ
  nn : ∀ q, 0 ≤ h q
  anti : AntitoneOn (fun t : ℝ => h (ENNReal.ofReal t)) (Set.Ici 0)
  convex : ConvexOn ℝ (Set.Ici 0) (discretePressure h χ)

variable {α : Type} [Fintype α] {l : ℝ}

lemma regular_rates (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) :
    RegularProfile (Low.rates A l) (log |l|⁻¹) := by
  have hp := Low.gap_pos hl hu
  refine ⟨hp,Low.rates_nn A l,rates_antitone A l,?_⟩
  have he : discretePressure (Low.rates A l) (log |l|⁻¹) =
      fun t => (log |l|⁻¹)⁻¹ • freeEnergy A l t := by
    funext t
    rw [smul_eq_mul,discretePressure,freeEnergy]
    ring
  rw [he]
  exact (free_convex A l).smul (inv_pos.mpr hp).le

variable [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ)

lemma regular_positive (hp : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1) :
    RegularProfile (profile p d l) (log |l|⁻¹) := by
  rcases constant_or_values d with ⟨c,hd⟩|hv
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have he (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l hd,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
    have h' : profile p d l = fun _ => 0 := by
      funext t
      simp only [profile,he,zero_div,ciInf_const]
    rw [h']
    refine ⟨Low.gap_pos hl hu,fun _ => le_rfl,fun _ _ _ _ _ => le_rfl,?_⟩
    have hz : discretePressure (fun _ => 0) (log |l|⁻¹) = fun _ => 0 := by
      funext t; simp [discretePressure]
    rw [hz]
    exact convexOn_const 0 (convex_Ici _)
  obtain ⟨C⟩ := Many.normalize p d hp hv
  rw [profile_eq C]
  exact regular_rates C.A hl hu

theorem regular (hl : l ≠ 0) (hu : |l| < 1) :
    RegularProfile (profile p d l) (log |l|⁻¹) := by
  obtain ⟨τ,ht,hp,hf⟩ := support_law p
  rw [profile_map _ hf]
  exact regular_positive _ _ hp hl hu

end
end Astra.Multifractal
