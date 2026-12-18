import Renyi.WPeak

/-! # Finite products and a uniform estimate near the origin -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {Q : ℕ} {β : ℝ}

def spec (β : ℝ) (Q n : ℕ) (t : ℝ) := ∏ i ∈ range n, Square.pure A Q (β⁻¹^i*t)

lemma spec_nn (β : ℝ) (Q n : ℕ) (t : ℝ) : 0 ≤ spec A β Q n t :=
  prod_nonneg fun _ _ => pure_nonneg ..

lemma spec_le (β : ℝ) (Q n : ℕ) (t : ℝ) : spec A β Q n t ≤ 1 :=
  prod_le_one₀ (fun _ _ => pure_nonneg ..) (fun _ _ => pure_le ..)

lemma spec_join (β : ℝ) (Q n k : ℕ) (x : ℝ) :
    spec A β Q (n+k) x = spec A β Q n x * spec A β Q k (β⁻¹^n*x) := by
  rw [spec,prod_range_add]
  exact congrArg (spec A β Q n x * ·) (prod_congr rfl fun i _ => by
    rw [pow_add,mul_comm (β⁻¹^n),mul_assoc])

lemma spec_anti (β : ℝ) (Q : ℕ) (t : ℝ) : Antitone (fun n => spec A β Q n t) := by
  intro n k h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  change spec A β Q (n+m) t ≤ _
  rw [spec_join]
  exact mul_le_of_le_one_right (spec_nn ..) (spec_le ..)

lemma spec_wave (β : ℝ) (Q n : ℕ) (t : ℝ) :
    ((twin A).iid (Fin n)).wave (fun _ => 1) (series β (phase A Q) n) t =
      spec A β Q n t := by
  simp only [Law.wave,one_mul]
  change ((twin A).iid (Fin n)).trig (series β (phase A Q) n) t = _
  rw [series_cos (twin_sym A Q)]
  simp only [spec,pure_cos]

lemma spec_small (hb : 1 < β) (hq : Period β Q) (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    1/2 ≤ spec A β Q n x := by
  rw [← spec_wave]
  refine le_trans (Law.const _ _).symm.le (Law.mono _ ?_)
  intro v
  rw [one_mul]
  have hv := phase_series A hb hq n v
  have ht : 0 ≤ β⁻¹^n*(1/8) := by positivity
  have hu : |x*series β (phase A Q) n v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (by linarith)
  have h2 := sq_le_sq.mpr (hu.trans (le_abs_self _))
  linarith [one_sub_sq_div_two_le_cos (x := x*series β (phase A Q) n v)]

end
end Astra.Spacing
