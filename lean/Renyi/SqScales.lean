import Renyi.SqDelays

/-!
# Counting distance scales of finite sums

For scales spaced by a factor β^n, count the bands meeting the nonzero
distance set of the n-step sums. This number is bounded uniformly in the
starting radius, in n, and even in the positions of the real digits.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {ι : Type} {β t : ℝ}

/-- At a chosen initial radius R, which annuli contain nonzero distances? -/
def distanceScales (β : ℝ) (z : ι → ℝ) (n : ℕ) (R : ℝ) : Set ℕ :=
  {j | ∃ x y : Fin n → ι, (β^n)^j * |series β z n x-series β z n y| ≤ R ∧
    R < (β^n)^(j+1) * |series β z n x-series β z n y|}

/-- A uniform finite bound on the number of occupied annuli. -/
def BoundedScales (β : ℝ) (z : ι → ℝ) :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R →
    ∃ J : Finset ℕ, J.card ≤ K ∧ distanceScales β z n R ⊆ ↑J

lemma scalar_series (β : ℝ) (z : ι → ℝ) (n : ℕ) (t : ℝ) (x : Fin n → ι) :
    series β (fun i => t*z i) n x = t * series β z n x := by
  simp only [series,mul_sum,mul_left_comm t]

lemma rescale_distance (β : ℝ) (z : ι → ℝ) (n j : ℕ) {t R : ℝ} (ht : 0 < t)
    (he : t*R = 1/128) :
    Occupied (β^n) (series β (fun i => t*z i) n) j ↔ j ∈ distanceScales β z n R := by
  simp only [Occupied,scalar_series,← mul_sub,abs_mul,abs_of_pos ht,
    distanceScales,Set.mem_ofPred_eq]
  have hx (i : ℕ) (a : ℝ) : (β^n)^i * (t*a) = t * ((β^n)^i*a) := mul_left_comm ..
  simp only [hx,← he,mul_le_mul_iff_of_pos_left ht,mul_lt_mul_iff_of_pos_left ht]

theorem uniform_scales (ι : Type) [Fintype ι] [Nonempty ι]
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) :
    ∃ K : ℕ, ∀ z : ι → ℝ, ∀ n : ℕ, 0 < n → ∀ R : ℝ, 0 < R →
      ∃ J : Finset ℕ, J.card ≤ K ∧ distanceScales β z n R ⊆ ↑J := by
  obtain ⟨K,hK⟩ := Scales.block_delays (ι := ι) hb ha
  refine ⟨K,fun z n hn R hR => ?_⟩
  let t := (1/128) / R
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨J,hj,h⟩ := hK (fun i => t*z i) n hn
  exact ⟨J,hj,fun j hj => h.has j ((rescale_distance β z n j ht
    (div_mul_cancel₀ _ hR.ne')).mpr hj)⟩

theorem algebraic_scales [Fintype ι] [Nonempty ι] (z : ι → ℝ)
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) : BoundedScales β z := by
  obtain ⟨K,hK⟩ := uniform_scales ι hb ha
  exact ⟨K,hK z⟩

lemma BoundedScales.delays {z : ι → ℝ} (h : BoundedScales β z) (ht : 0 < t) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∃ J, J.card ≤ K ∧ Delays (β^n) (series β (fun i => t*z i) n) J := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K+1,Nat.succ_pos _,fun n hn => ?_⟩
  obtain ⟨J,hj,h⟩ := hK n hn ((1/128)/t) (by positivity)
  exact ⟨insert 0 J,(card_insert_le _ _).trans (Nat.add_le_add_right hj _),
    mem_insert_self ..,fun i hi => mem_insert_of_mem
      (h ((rescale_distance β z n i ht (mul_div_cancel₀ _ ht.ne')).mp hi))⟩

end
end Astra.Square
#print axioms Astra.Square.uniform_scales
