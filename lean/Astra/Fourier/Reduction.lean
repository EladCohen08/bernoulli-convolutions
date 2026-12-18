import Astra.Fourier.Defs

/-!
# From deviations to Fourier decay (the product step of Section 8)

If `|t| = π ξ α^N`, then the first `N` cosine factors of `μ̂(t)` are `|cos(π ξ α^i)|`,
`1 ≤ i ≤ N`, and each deviation `‖ξ α^i‖ ≥ 1/H` contributes a factor at most `cos(π/H)`.
-/

noncomputable section

open Real MeasureTheory

namespace Astra.Fourier

lemma distZ_le_half (t : ℝ) : distZ t ≤ 1 / 2 := by
  unfold distZ; exact abs_sub_round t

lemma abs_cos_pi_mul_eq (t : ℝ) : |cos (π * t)| = cos (π * distZ t) := by
  have h1 : π * t = π * (t - round t) + (round t : ℤ) * π := by ring
  rw [h1, cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, distZ]
  rw [← cos_abs, abs_mul, abs_of_pos pi_pos]
  refine abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := abs_nonneg (t - round t); nlinarith [pi_pos]
  · have := abs_sub_round t; nlinarith [pi_pos]

/-- A deviation `‖t‖ ≥ δ` (with `0 ≤ δ`) forces `|cos πt| ≤ cos πδ`. -/
lemma abs_cos_pi_le {t δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ distZ t) :
    |cos (π * t)| ≤ cos (π * δ) := by
  rw [abs_cos_pi_mul_eq]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
  have := distZ_le_half t; nlinarith [pi_pos]

lemma prod_range_reflect_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∏ j ∈ Finset.range N, g (N - j) = ∏ i ∈ Finset.Icc 1 N, g i := by
  refine Finset.prod_nbij' (fun j => N - j) (fun i => N - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_range] at hj; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi; omega
  · intro j _; rfl

/-- The product bound: `|μ̂(t)| ≤ cos(π/H)^{#𝒟}` when `|t| = π ξ α^N`. -/
theorem norm_charFun_le_cos_pow {α : ℝ} (hα : 1 < α) {H : ℝ} (hH : 2 ≤ H)
    {t ξ : ℝ} {N : ℕ} (ht : |t| = π * ξ * α ^ N) :
    ‖charFun (bernoulliConv α) t‖ ≤ cos (π / H) ^ (devSet α ξ (1 / H) N).card := by
  have hα0 : 0 < α := by linarith
  refine (norm_charFun_le_prod hα t N).trans ?_
  set g : ℕ → ℝ := fun i => |cos (π * (ξ * α ^ i))|
  have hfac : ∀ j ∈ Finset.range N, |cos (t * α⁻¹ ^ j)| = g (N - j) := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    simp only [g]
    rw [← cos_abs (t * _), abs_mul, ht, abs_of_pos (pow_pos (inv_pos.mpr hα0) _)]
    congr 2
    rw [inv_pow, mul_assoc, mul_assoc, ← div_eq_mul_inv, pow_sub₀ _ hα0.ne' hjN]
    ring
  rw [Finset.prod_congr rfl hfac, prod_range_reflect_Icc g N]
  have hg0 : ∀ i, 0 ≤ g i := fun i => abs_nonneg _
  have hsub : devSet α ξ (1 / H) N ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  rw [← Finset.prod_sdiff hsub]
  calc (∏ i ∈ Finset.Icc 1 N \ devSet α ξ (1 / H) N, g i) * ∏ i ∈ devSet α ξ (1 / H) N, g i
      ≤ 1 * ∏ i ∈ devSet α ξ (1 / H) N, g i := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun i _ => hg0 i))
        exact Finset.prod_le_one₀ (fun i _ => hg0 i) (fun i _ => abs_cos_le_one _)
    _ = ∏ i ∈ devSet α ξ (1 / H) N, g i := one_mul _
    _ ≤ ∏ _i ∈ devSet α ξ (1 / H) N, cos (π / H) := by
        refine Finset.prod_le_prod₀ (fun i _ => hg0 i) (fun i hi => ?_)
        have hi' := (Finset.mem_filter.mp hi).2
        have h := abs_cos_pi_le (t := ξ * α ^ i) (by positivity) hi'
        simpa [g, div_eq_mul_inv] using h
    _ = cos (π / H) ^ (devSet α ξ (1 / H) N).card := Finset.prod_const _

/-- Every large frequency has the form `|t| = π ξ α^N` with `1 ≤ ξ < α`. -/
lemma exists_scale {α : ℝ} (hα : 1 < α) {t : ℝ} (ht : π ≤ |t|) :
    ∃ (N : ℕ) (ξ : ℝ), 1 ≤ ξ ∧ ξ < α ∧ |t| = π * ξ * α ^ N ∧
      α ^ N ≤ |t| / π ∧ |t| / π < α ^ (N + 1) := by
  have hy : 1 ≤ |t| / π := by rw [le_div_iff₀ pi_pos]; linarith
  obtain ⟨N, h1, h2⟩ := exists_nat_pow_near hy hα
  have hαN : 0 < α ^ N := pow_pos (by linarith) N
  refine ⟨N, |t| / π / α ^ N, ?_, ?_, ?_, h1, h2⟩
  · rw [le_div_iff₀ hαN]; linarith
  · rw [div_lt_iff₀ hαN, ← pow_succ']; exact h2
  · field_simp

/-- `0 ≤ cos(π/H) < 1` for `H ≥ 2`. -/
lemma cos_pi_div_lt_one {H : ℝ} (hH : 2 ≤ H) : cos (π / H) < 1 ∧ 0 ≤ cos (π / H) := by
  have hH0 : 0 < H := by linarith
  have hpos : 0 < π / H := div_pos pi_pos hH0
  have hle : π / H ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hH
  constructor
  · rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hle hpos
  · exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩

end Astra.Fourier
