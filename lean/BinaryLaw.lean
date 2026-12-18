import Algebraic

/-! # The algebraic binary theorem, with its assumptions expanded -/
open Finset MeasureTheory ProbabilityTheory Real
namespace Astra

/-- Suppose λ is algebraic and no two distinct finite words have the same sum.
Under this hypothesis absolute continuity holds exactly above the strict
entropy threshold. Neither separation rates nor Fourier bounds are assumed. -/
theorem binary_law (lam : ℝ) (h0 : 1/2 < lam) (h1 : lam < 1)
    (alg : IsAlgebraic ℚ lam)
    (distinct : ∀ n : ℕ, ∀ u v : ℕ → Bool, (∃ i < n, u i ≠ v i) →
      ∑ i ∈ range n, lam ^ i * (if u i then (1:ℝ) else 0) ≠
      ∑ i ∈ range n, lam ^ i * (if v i then (1:ℝ) else 0))
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (Measure.infinitePi (fun _ : ℕ =>
      bernoulliMeasure true false (⟨p,hp.le,hp'.le⟩ : Set.Icc (0:ℝ) 1))).map
      (fun ω : ℕ → Bool => ∑' i, lam^i * (if ω i then (1:ℝ) else 0)) ≪
        (volume : Measure ℝ) ↔
      log (1 / lam) < -(p * log p) - (1-p) * log (1-p) := by
  have hl : 0 < lam := by linarith
  have ha : 1 < lam⁻¹ := one_lt_inv₀ hl |>.mpr h1
  have ha' : lam⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hl]
    linarith
  have hd : Density.NoOverlap (lam⁻¹)⁻¹ := by rw [inv_inv]; exact distinct
  have h := no_overlap_density_iff ha ha' alg.inv hd hp hp'
  rw [inv_inv] at h
  unfold Density.bernoulliConv Density.bitsMeasure Density.bitMeasure at h
  rw [show binEntropy p = -(p * log p) - (1-p) * log (1-p) by
    unfold binEntropy; rw [log_inv,log_inv]; ring] at h
  simp only [Set.projIcc_of_mem _ (show p ∈ Set.Icc (0:ℝ) 1 from ⟨hp.le,hp'.le⟩)] at h
  rw [one_div]
  exact h

end Astra
#print axioms Astra.binary_law
