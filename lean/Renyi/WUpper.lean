import Renyi.WNear
import Renyi.WScore

/-! # A uniform bound for every translated interval -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β K ρ : ℝ} {Q : ℕ}

def Windows (β : ℝ) (f : ℕ → ℝ → ℝ) (C : ℝ) :=
  ∀ (n : ℕ) (z : ℝ) (s : Finset ℤ), (∀ i ∈ s, |(i:ℝ)-z| ≤ β^n) → ∑ i ∈ s, f n i ≤ C

theorem upper (h : Size A β K) (hg : Gap A β ρ) (hr : 0 < ρ) (hq : Period β Q) :
    ∃ C : ℝ, 0 < C ∧ Windows β (spec A β Q) C := by
  have ha := angle_pos hq.pos
  let U := max 1 (1/(angle Q*ρ))
  have hu : 1 ≤ U := le_max_left ..
  have hu' := zero_lt_one.trans_le hu
  have hr' : 1 ≤ U*angle Q*ρ := by
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  have hb := zero_lt_one.trans h.base
  refine ⟨windowC * U * exp (16*K),mul_pos (mul_pos windowC_pos hu') (exp_pos _),?_⟩
  intro n z s hi
  have h1 := one_le_pow₀ h.base.le (n := n)
  have hr'' := one_le_mul_of_one_le_of_one_le hu h1
  let P := (twin A).iid (Fin n)
  let X := series β (phase A Q) n
  have hx (x) (_ : (0:ℝ)<1) : |X x| ≤ 1 := by
    unfold X
    linarith only [phase_series A h.base hq n x,
      show 0 ≤ β⁻¹^n*(1/8) by positivity]
  have hw (i : ℤ) : 0 ≤ P.wave (fun _ => 1) X i := by
    rw [spec_wave]; exact spec_nn ..
  have hs (i : ℤ) (hi' : i ∈ s) : |(i:ℝ)-z| ≤ 12*(U*β^n) := by
    refine (hi i hi').trans ?_
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ β^n by positivity)]
  have hh := P.upper_window hr'' (fun _ => zero_le_one) hx hw
    (by positivity : 0 ≤ exp (16*K)/β^n) (small_diff h hg hq.pos hu hr' n) z s hs
  simp only [P,X,spec_wave] at hh
  exact hh.trans_eq (by field_simp)

end
end Astra.Spacing
