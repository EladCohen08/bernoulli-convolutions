import Renyi.RVSpread

/-! # Relocating a full-measure subset of the support -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} {b : ℝ}

lemma support_homeomorph (μ : Measure ℝ) (f : ℝ ≃ₜ ℝ) :
    (μ.map f).support = f '' μ.support := by
  have hc := f.isClosedMap _ (Measure.isClosed_support (μ := μ))
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hc ?_) ?_
  · change ∀ᵐ x ∂μ.map f, x ∈ f '' μ.support
    exact (ae_map_iff f.continuous.measurable.aemeasurable hc.measurableSet).mpr
      ((show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono fun x hx => Set.mem_image_of_mem f hx)
  rintro _ ⟨x,hx,rfl⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V,hvu,ho,hv⟩ := _root_.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hvu)
  rw [Measure.map_apply f.continuous.measurable ho.measurableSet]
  exact (Measure.mem_support_iff_forall x).mp hx _ (f.continuous.continuousAt (ho.mem_nhds hv))

lemma support_affine (μ : Measure ℝ) (c : ℝ) (hb : 0 < b) :
    (μ.map (fun x => c+b*x)).support = (fun x => c+b*x) '' μ.support :=
  support_homeomorph μ ((Homeomorph.mulLeft₀ b hb.ne').trans (Homeomorph.addLeft c))

lemma length_transfer {p q : ℝ → Prop} (c : ℝ) (hb : 0 < b)
    (hp : ∀ᵐ x ∂volume.restrict μ.support, p x) (hf : ∀ x, p x → q (c+b*x)) :
    ∀ᵐ y ∂volume.restrict (μ.map (fun x => c+b*x)).support, q y := by
  have h := (ae_restrict_iff' Measure.isClosed_support.measurableSet).mp hp
  rw [ae_restrict_iff' Measure.isClosed_support.measurableSet,support_affine _ _ hb]
  let E := {y | ¬(y ∈ (fun x => c+b*x) '' μ.support → q y)}
  have hz : volume ((fun x => c+b*x) ⁻¹' E) = 0 := by
    change volume {x | ¬(c+b*x ∈ (fun y => c+b*y) '' μ.support → q (c+b*x))} = 0
    rw [← ae_iff]
    filter_upwards [h] with x hx
    rintro ⟨z,hz,he⟩
    exact hf x (hx (by rwa [← mul_left_cancel₀ hb.ne' (add_left_cancel he)]))
  rw [Overlap.volume_affine _ hb] at hz
  exact ae_iff.mpr ((mul_eq_zero.mp hz).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne')

lemma Spread.affine (h : Spread μ) (c : ℝ) (hb : 0 < b) :
    Spread (μ.map (fun x => c+b*x)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hm he
  rw [Measure.map_apply (by fun_prop) hm] at he
  have hx : ∀ᵐ x ∂volume.restrict μ.support, c+b*x ∉ E := by
    rw [ae_iff]
    simpa using! (show volume.restrict μ.support ((fun x => c+b*x) ⁻¹' E) = 0 from h he)
  have ht := length_transfer (q := fun y => y ∉ E) c hb hx (fun _ h => h)
  simpa using ae_iff.mp ht

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l : ℝ} {m n : ℕ}

theorem spread (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (hac : law A l ≪ volume) : Spread (law A l) := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have h0 := sq_pos_of_ne_zero hl
  have h2 : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  rw [grouped_law C (by decide) hu h0,Many.affine_iff C.pos] at hac
  rw [grouped_law C (by decide) hu h0]
  exact (spread_positive C.A h0 h2 hac).affine _ C.pos

end
end Astra.Scenery
