import Renyi.RVLower

/-! # Local dimension at a typical point for Lebesgue measure on the support -/
open Finset Real
open scoped Classical
namespace Astra.RandomSeries
open Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Scenery
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : Measure α} [IsProbabilityMeasure p] {d : α → ℝ} {l β : ℝ}

variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
include hl hb ha hp hs

lemma full_access (hw : ∀ i, 0 < p.real {i}) (hh : log β < profile p d l 0) :
    LengthAccess (distribution p d l) (firstSlope (pressure p d l)) := by
  rcases constant_or_values d with ⟨c,h⟩|h
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have he (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l h,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
    have hv : profile p d l 0 = 0 := by simp [profile,he]
    exact ((log_pos hb).not_ge (hh.le.trans_eq hv)).elim
  obtain ⟨C⟩ := Many.normalize p d hw h
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have H := full_bounds p d hn hu
  unfold pressure at H ⊢
  rw [distribution_eq C l hu,profile_eq C]
  rw [profile_eq C] at hh H
  have hχ : log |l|⁻¹ = log β := by rw [hl,inv_inv]
  exact (access_normal C.A hl hb ha hp hs (hχ.trans_lt hh) H).affine _ C.pos

variable (p d) in
lemma length_access (hh : log β < profile p d l 0) :
    LengthAccess (distribution p d l) (supportExponent p d l) := by
  obtain ⟨τ,ht,hw,hf⟩ := support_law p
  unfold supportExponent pressure
  rw [distribution_map hf,profile_map _ hf]
  rw [profile_map _ hf] at hh
  exact full_access hl hb ha hp hs hw hh

variable (p d) in
/-- With excess counting entropy, the support has positive length and
the local dimension at length-almost every point is the slope at zero.
The series law itself may be singular and the exponent may exceed one. -/
theorem length_dimension (hh : log β < profile p d l 0) :
    0 < volume (distribution p d l).support ∧
    ∀ᵐ x ∂volume.restrict (distribution p d l).support,
      x ∈ level (distribution p d l) (supportExponent p d l) := by
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution;infer_instance
  have H := full_bounds p d hn hu
  have h0 : pressure p d l 0 = 1 := by
    rw [pressure,metricPressure,sub_zero,one_mul,ENNReal.ofReal_zero,
      transform_zero _ (Low.gap_pos hn hu),hl,inv_inv,min_eq_left ((one_le_div (log_pos hb)).mpr hh.le)]
  have h := (H.boundary H.order le_rfl).sharp
  rw [H.first_value (pressure_convex p d hn hu),h0] at h
  have he := length_access p d hl hb ha hp hs hh
  exact ⟨he.1,he.level (full p d hn hu).2.thick
    (D := fun t => transform (profile p d l) (log |l|⁻¹) (ENNReal.ofReal t))
    (fun _ ht => moment_dimension p d hn hu ht.le) h⟩

#print axioms length_dimension

end
end Astra.RandomSeries
