import Renyi.RVGroup
import Renyi.RVPoint

/-! # A lower bound on the original mass at a typical point for length -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

/-- The conclusion includes positive length to prevent vacuous statements. -/
def LengthAccess (μ : Measure ℝ) (a : ℝ) : Prop :=
  0 < volume μ.support ∧ ∀ c : ℝ, a < c → ∀ᵐ x ∂volume.restrict μ.support, Access μ x c

lemma support_positive {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ ≪ volume) :
    0 < volume μ.support := by
  by_contra! he
  have h0 := h (nonpos_iff_eq_zero.mp he)
  have h1 : ∀ᵐ x ∂μ, x ∉ μ.support := ae_iff.mpr (by simpa using h0)
  obtain ⟨x,hx,hx'⟩ := (h1.and (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)).exists
  exact hx hx'

lemma affine_positive {μ : Measure ℝ} {b : ℝ} (c : ℝ) (hb : 0 < b)
    (h : 0 < volume μ.support) : 0 < volume (μ.map (fun x => c+b*x)).support := by
  rw [support_affine _ c hb]
  have hi : Function.Injective (fun x : ℝ => c+b*x) :=
    fun _ _ he => mul_left_cancel₀ hb.ne' (add_left_cancel he)
  by_contra! he
  have hz := Overlap.volume_affine b hb c ((fun x => c+b*x) '' μ.support)
  rw [Set.preimage_image_eq _ hi,nonpos_iff_eq_zero.mp he,mul_zero] at hz
  exact h.ne' hz

lemma LengthAccess.affine {μ : Measure ℝ} {a b : ℝ} (h : LengthAccess μ a)
    (c : ℝ) (hb : 0 < b) : LengthAccess (μ.map (fun x => c+b*x)) a := by
  refine ⟨affine_positive c hb h.1,fun t ht => ?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  exact length_transfer c hb (h.2 r hr) fun _ hx => hx.affine c hb hr'

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

lemma access_of_block (hl : l ≠ 0) (hu : |l| < 1) (hm : 0 < m)
    (C : Grouping A l m) {R : Law (Word α m)} (hr : R.Full)
    (ha : 0 ≤ a) (hab : a < b)
    (hc : R.E ((wordLaw A m).info (val A m l)) < (a*log |l|⁻¹)*m)
    (hac : law (Low.reweight C hr) (l^m) ≪ volume) :
    0 < volume (law A l).support ∧
      ∀ᵐ x ∂volume.restrict (law A l).support, Access (law A l) x b := by
  let B := Low.reweight C hr
  have hm0 := pow_ne_zero m hl
  have hm1 : |l^m| < 1 := by rw [abs_pow];exact pow_lt_one₀ (abs_nonneg _) hu hm.ne'
  have hs : (law C.A (l^m)).support = (law B (l^m)).support :=
    common_support rfl hm0 hm1
  have he : (single B).E ((single C.A).info C.A.d) < a*log |l^m|⁻¹ := by
    rw [abs_pow,← inv_pow,log_pow,show a*(m*log |l|⁻¹) = (a*log |l|⁻¹)*m by ring]
    rw [funext (info_block C)]
    exact hc
  obtain ⟨w,hw,hw'⟩ := exists_between he
  have ht := tilted_cost (B := B) (A := C.A) rfl hm1 hw
  have h : ∀ᵐ x ∂volume.restrict (law C.A (l^m)).support, Access (law C.A (l^m)) x a := by
    rw [hs]
    apply (show volume.restrict (law B (l^m)).support ≪ law B (l^m) from
      spread B hm0 hm1 hac).ae_le
    filter_upwards [ht] with x hx using interpolate (abs_pos.mpr hm0) hm1 ha hw' hx
  rw [signed_group C hm hu]
  refine ⟨affine_positive _ C.pos (hs.symm ▸ support_positive hac),?_⟩
  exact length_transfer _ C.pos h fun _ hx => hx.affine _ C.pos hab

end
end Astra.Scenery
