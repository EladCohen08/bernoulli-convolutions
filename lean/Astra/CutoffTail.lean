import Astra.Cutoff

/-! # Spatial decay of the chosen cutoff and its dyadic band -/
open Real Filter MeasureTheory
open scoped SchwartzMap FourierTransform
namespace Astra.Information
noncomputable section

lemma phi_decay (k : ℕ) (x : ℝ) :
    |x|^k * |phi x| ≤ (SchwartzMap.seminorm ℝ k 0) (𝓕⁻ cutoff) := by
  have h := SchwartzMap.le_seminorm ℝ k 0 (𝓕⁻ cutoff) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← phi_real,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

theorem phi_tail : ∃ M > (0:ℝ), ∀ x, |phi x| ≤ M * bell x ^ 2 := by
  let A := fun k => (SchwartzMap.seminorm ℝ k 0) (𝓕⁻ cutoff)
  refine ⟨1 + A 0 + 2*A 2 + A 4, by unfold A; positivity,fun x => ?_⟩
  have h (k) : |x|^k * |phi x| ≤ A k := phi_decay k x
  have h4 := h 4
  rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_abs] at h4
  have h2 := h 2
  rw [sq_abs] at h2
  unfold bell
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [h 0,h2,h4]

theorem psi_kernel : ∃ M > (0:ℝ), Annular M psi ∧ ∀ x, |psi x| ≤ M * bell x ^ 2 := by
  obtain ⟨A,hA,h⟩ := phi_tail
  let M := max (3*A) (∫ t, ‖spectrum t‖)
  have hM : 3*A ≤ M := le_max_left _ _
  refine ⟨M,lt_of_lt_of_le (by positivity) hM,⟨spectrum,spectrum_int,le_max_right _ _,
    spectrum_support,psi_inverse⟩, fun x => ?_⟩
  have he : bell (2*x) ≤ bell x :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
  have hb := (h (2*x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (bell_pos _).le he 2) hA.le)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb,h x,mul_le_mul_of_nonneg_right hM (sq_nonneg (bell x))]

theorem psi_band (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / lam) < binEntropy p) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ H : TestLaw, H 1 ≤ (n:ℝ)^(-R) ∧
          (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ H f ∧ H f ≤ prefixLaw hp hp' lam n f) ∧
          (∀ x, |prefixLaw hp hp' lam n (testAt x s psi)| ≤
            (n:ℝ)^(-ε) * prefixLaw hp hp' lam n (testAt x s bell) +
              C * H (testAt x s bell)) ∧
          (∃ I : Set ℝ, Mixture I 0 H) := by
  obtain ⟨M,hM,hu,ht⟩ := psi_kernel
  exact ⟨2*M,by positivity,prefix_band lam h0 h1 hdist hp hp' hsur hM.le hu ht hR⟩

end
end Astra.Information
#print axioms Astra.Information.psi_band
