import Renyi.GBands
import Renyi.GAc

/-! # Absolute continuity above the entropy threshold for every expanding base with a Mahler gap -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Filter
noncomputable section

open Analysis Density Information Many MeasureTheory
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {β : ℝ}

/-- Absorb the finitely many exceptional indices into a single constant. -/
private lemma extend_bound (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ᶠ j : ℕ in atTop, f j ≤ K * (1 / (j:ℝ)^2)) :
    ∃ C : ℝ, ∀ j : ℕ, f j ≤ C * (1 / ((j+1:ℕ):ℝ)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := ((Finset.range (N+1)).finite_toSet.image
    (fun j : ℕ => f j * ((j+1:ℕ):ℝ)^2)).bddAbove
  refine ⟨max B (4 * |K|),fun j => ?_⟩
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  by_cases hj : j ≤ N
  · exact (hB ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩).trans (le_max_left _ _)
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hK := (hN j (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hK
  have hg : ((j+1:ℕ):ℝ)^2 ≤ 4 * (j:ℝ)^2 := by push_cast; nlinarith
  apply le_trans _ (le_max_right _ _)
  rcases le_total 0 (f j) with hp | hn
  · linarith only [hK,mul_le_mul_of_nonneg_left hg hp]
  exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)

theorem density_of_fine (A : Alphabet α) {l H : ℝ} (hl : 0 < l) (hu : l < 1)
    (hf : Fine A l H) (hs : log (1/l) < H) (hd : FourierDecay (law A l)) :
    law A l ≪ volume := by
  obtain ⟨K,h⟩ := all_bands A l hl hu hf hs hd 2
  exact ac_of_band_decay ⟨phi,phi_cont,phi_int,phi_mass,extend_bound _ K h⟩

theorem density (A : Alphabet α) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < rate A β⁻¹) :
    law A β⁻¹ ≪ volume := by
  obtain ⟨H,hH,hf⟩ := fine A hb ha hp hs hh
  obtain ⟨F,hF⟩ := Square.base_exists hb ha hp hs
  exact density_of_fine A (by positivity) (inv_lt_one_of_one_lt₀ hb) hf
    (by simpa only [one_div,inv_inv] using hH) (biased_decay A hF)

/-- Coincidences at every length enter the entropy. Neither the digit positions
nor the probabilities need to be algebraic. -/
theorem absolute_continuity (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)
    (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hh : log β < entropyRate μ d β⁻¹) :
    distribution μ d β⁻¹ ≪ volume := by
  obtain ⟨C⟩ := normalize μ d hw hne
  rw [C.law_eq (by positivity) (inv_lt_one_of_one_lt₀ hb),affine_iff C.pos]
  rw [C.rate_eq] at hh
  exact density C.A hb ha hp hs hh

end
end Astra.Resolution
