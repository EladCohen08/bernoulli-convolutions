import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reductions for the Fourier question

The two root tests refer to the primitive minimal polynomial with positive
leading coefficient. The implication below works even without irreducibility.
Frequencies are real and the estimates hold on both tails.
-/

open Polynomial Filter Real
namespace Astra

def Inside (p : ℤ[X]) (a : ℝ) : Prop :=
  p.Monic ∧ ∀ z ∈ p.aroots ℂ, z ≠ (a : ℂ) → ‖z‖ < 1

def Boundary (p : ℤ[X]) (a : ℝ) : Prop :=
  p.Monic ∧ (∀ z ∈ p.aroots ℂ, z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
    ∃ z ∈ p.aroots ℂ, z ≠ (a : ℂ) ∧ ‖z‖ = 1

/-- Peel off the distinguished real root. Either the remaining factors
force a strict Mahler gap, or the polynomial passes one of the two tests. -/
theorem mahler_gap {p : ℤ[X]} {a : ℝ} (ha : 1 < a) (hp : 0 < p.leadingCoeff)
    (hz : (a : ℂ) ∈ p.aroots ℂ) (hi : ¬ Inside p a) (hb : ¬ Boundary p a) :
    a < (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  classical
  have ha0 : 0 < a := by linarith
  let s := (p.aroots ℂ).erase (a : ℂ)
  let f : ℂ → ℝ := fun z => max 1 ‖z‖
  have hprod : 1 ≤ (s.map f).prod := by
    apply Multiset.one_le_prod
    intro x hx
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_left _ _
  have hlead : (1 : ℝ) ≤ p.leadingCoeff := by exact_mod_cast hp
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
  change a < ‖(p.leadingCoeff : ℂ)‖ * ((p.aroots ℂ).map f).prod
  have hnorm : ‖(p.leadingCoeff : ℂ)‖ = (p.leadingCoeff : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfa : f a = a := by
    simp [f, Complex.norm_real, Real.norm_of_nonneg ha0.le, max_eq_right ha.le]
  rw [hnorm, ← Multiset.cons_erase hz, Multiset.map_cons, Multiset.prod_cons, hfa]
  change a < (p.leadingCoeff : ℝ) * (a * (s.map f).prod)
  by_cases hm : p.Monic
  · rw [hm.leadingCoeff, Int.cast_one, one_mul]
    have ho : ∃ z ∈ p.aroots ℂ, z ≠ (a : ℂ) ∧ 1 < ‖z‖ := by
      by_contra! h
      apply hi
      refine ⟨hm, fun z hz' ne => (h z hz' ne).lt_of_ne ?_⟩
      exact fun he => hb ⟨hm, h, z, hz', ne, he⟩
    obtain ⟨z, hmem, ne, hgt⟩ := ho
    have hz' : z ∈ s := (Multiset.mem_erase_of_ne ne).mpr hmem
    exact lt_mul_of_one_lt_right ha0 <|
      lt_of_lt_of_le (hgt.trans_le (le_max_right 1 ‖z‖))
        (Multiset.mem_le_prod_of_one_le (f := f) (fun _ => le_max_left _ _) hz')
  · have hgt : (1 : ℝ) < p.leadingCoeff := hlead.lt_of_ne (by
      intro h
      exact hm (show p.leadingCoeff = 1 by exact_mod_cast h.symm))
    exact lt_of_le_of_lt (le_mul_of_one_le_right ha0.le hprod)
      (lt_mul_of_one_lt_left (by positivity) hgt)

/-- The weaker of the two rates in the algebraic powers draft suffices. -/
def SlowBound (g : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| →
    g t ≤ exp (-c * (log (log |t|) / log (log (log |t|))) ^ 2)

def RapidLog (g : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → g t ≤ (log |t|) ^ (-A)

theorem exponent_comparison {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, A * u ≤ c * (u / log u) ^ 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (div_pos hc hA)
  filter_upwards [h, eventually_gt_atTop 1] with u hu hu1
  have hu0 : 0 < u := by linarith
  have hl := Real.log_pos hu1
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hu0.le, div_mul_eq_mul_div] at hu
  have hi := mul_le_mul_of_nonneg_right ((le_div_iff₀ hA).mp hu) hu0.le
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hi]

theorem rapid_of_slow {g : ℝ → ℝ} (h : SlowBound g) : RapidLog g := by
  obtain ⟨c, hc, R, hg⟩ := h
  intro A hA
  obtain ⟨B, hB⟩ := eventually_atTop.1 <|
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (exponent_comparison hA hc)
  refine ⟨max (max B R) 2, fun t ht => (hg t ((le_max_right B R).trans
    ((le_max_left _ _).trans ht))).trans ?_⟩
  have h2 := (le_max_right _ _).trans ht
  have hlog := Real.log_pos (show 1 < |t| by linarith)
  have hi := hB |t| ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
  simp only [Function.comp_apply] at hi
  rw [Real.rpow_def_of_pos hlog, Real.exp_le_exp]
  linarith only [hi]

end Astra
#print axioms Astra.mahler_gap
#print axioms Astra.rapid_of_slow
