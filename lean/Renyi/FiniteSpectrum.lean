import Renyi.SignedBounds
import Renyi.EnvelopeStatement

/-! # Finite certification of the entire dimension spectrum -/
open MeasureTheory Real Filter Topology
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

lemma transform_le {h : ℝ≥0∞ → ℝ} {χ : ℝ} (hc : 0 < χ) (hn : ∀ q, 0 ≤ h q)
    (q : ℝ≥0∞) (u : Set.Icc (0:ℝ) 1) :
    transform h χ q ≤ 1-(u:ℝ) + (u:ℝ) * (h (harmonic q u) / χ) := by
  refine ciInf_le (f := fun v : Set.Icc (0:ℝ) 1 =>
    (1-(v:ℝ)) + (v:ℝ)*(h (harmonic q v) / χ)) ⟨0,?_⟩ u
  rintro _ ⟨v,rfl⟩
  exact add_nonneg (sub_nonneg.mpr v.property.2)
    (mul_nonneg v.property.1 (div_nonneg (hn _) hc.le))

/-- The transform preserves order and scales uniform errors by at most 1/χ. -/
lemma transform_mono_error {f g : ℝ≥0∞ → ℝ} {χ δ : ℝ} (hc : 0 < χ) (hd : 0 ≤ δ)
    (hf : ∀ q, 0 ≤ f q) (h1 : ∀ q, f q ≤ g q) (h2 : ∀ q, g q ≤ f q + δ)
    (q : ℝ≥0∞) :
    transform f χ q ≤ transform g χ q ∧ transform g χ q ≤ transform f χ q + δ/χ := by
  have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  constructor
  · refine le_ciInf fun u => (transform_le hc hf q u).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (h1 _) hc.le) u.property.1)
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun u => ?_
  have hg := transform_le hc (fun t => (hf t).trans (h1 t)) q u
  have hh := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (h2 (harmonic q u)) hc.le) u.property.1
  rw [add_div,mul_add] at hh
  linarith only [hg,hh,mul_le_of_le_one_left (div_nonneg hd hc.le) u.property.2]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : Measure α} [IsProbabilityMeasure p] {d : α → ℝ} {l : ℝ}

omit [MeasurableSingletonClass α] [IsProbabilityMeasure p] in
theorem Estimate.spectrum_bound {E : ℝ} {s : ℕ} (h : Estimate p d l E s)
    (hl : l ≠ 0) (hu : |l| < 1) : SpectrumEstimate p d l E s := by
  refine ⟨h,fun n hn q => ?_⟩
  have hd := h.2 n hn
  have hh := log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  have he := transform_mono_error (Low.gap_pos hl hu)
    (div_nonneg (add_nonneg h.1 (mul_nonneg (Nat.cast_nonneg s) hh)) (Nat.cast_nonneg n))
    (fun r => (hd r).1) (fun r => (hd r).2.1) (fun r => (hd r).2.2) q
  rwa [div_div] at he

omit [IsProbabilityMeasure p] in
lemma coordinates_estimate (C : Many.Coordinates p d) (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), Estimate p d l E s := by
  obtain ⟨E,s,hE,h⟩ := Low.all_discrete C.A hl hu
  refine ⟨E,s,hE,fun n hn r => ?_⟩
  rw [profile_eq C,blockProfile,entropy_eq C]
  have hn' : 0 < (n:ℝ) := by positivity
  refine ⟨Low.rates_nn ..,(le_div_iff₀' hn').mpr (Low.discrete_lower C.A l r hn),?_⟩
  have hh := div_le_div_of_nonneg_right (h n hn r) hn'.le
  rwa [add_div,mul_div_cancel_left₀ _ hn'.ne'] at hh

lemma positive_estimate (hp : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), Estimate p d l E s := by
  rcases constant_or_values d with ⟨_,hc⟩|he
  · have : Nonempty α := nonempty_of_isProbabilityMeasure p
    have hz (q n) : entropy p d l q n = 0 := by
      simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l hc,ciSup_const,
        one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,Finset.sum_const_zero,ite_self]
    exact ⟨0,0,le_rfl,fun n _ q => by simp [blockProfile,profile,hz]⟩
  obtain ⟨C⟩ := Many.normalize p d hp he
  exact coordinates_estimate C hl hu

/-- A single logarithmic error controls all orders, including zero,
one and infinity. No arithmetic or separation assumption is required. -/
theorem uniform_estimate (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ)
    (hl : l ≠ 0) (hu : |l| < 1) : ∃ (E : ℝ) (s : ℕ), SpectrumEstimate p d l E s := by
  obtain ⟨σ,hs,hp,hf⟩ := support_law p
  obtain ⟨E,s,h⟩ := positive_estimate (d := d ∘ Subtype.val) hp hl hu
  refine ⟨E,s,Estimate.spectrum_bound ?_ hl hu⟩
  unfold Estimate blockProfile
  simp only [profile_map _ hf,entropy_map _ hf]
  exact h

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.uniform_estimate
