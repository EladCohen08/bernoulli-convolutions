import Renyi.WCount
import Renyi.WScore

/-! # A lower bound on every long frequency interval at the origin -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β K R : ℝ}

lemma lower (h : Size A β K) (Q n : ℕ) (hR : 1 ≤ R) :
    R ≤ 2*K * ∑ i ∈ frame (R*β^n), spec A β Q n i := by
  have hh : 1 ≤ R*β^n := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ h.base.le)
  let P := (twin A).iid (Fin n)
  let X := series β (phase A Q) n
  have h1 := P.lower_gate (X := X) hh (fun _ => zero_le_one)
    (fun i => spec A β Q n i) (fun i => spec_nn ..) (fun i => (spec_wave ..).le)
  simp only [one_mul] at h1
  have h2 : collision A β⁻¹ n 0 ≤ P.E (fun x => flag (R*β^n*|X x| ≤ 1)) := by
    change _ ≤ P.pr (fun x => R*β^n*|X x| ≤ 1)
    unfold P X
    rw [zip_pr A β Q n (fun t => R*β^n*|t| ≤ 1)]
    apply Law.mono
    intro w
    apply flag_mono
    intro hw
    simp [abs_nonpos_iff.mp hw]
  have h3 := (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hh)).trans h1
  linarith only [mul_le_mul_of_nonneg_left (h.collision_lower n) (zero_le_one.trans hR),
    mul_le_mul_of_nonneg_left h3 h.pos.le]

end
end Astra.Spacing
