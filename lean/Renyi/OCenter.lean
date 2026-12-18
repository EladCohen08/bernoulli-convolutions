import Renyi.OOffer
import Renyi.OWallet

/-! # Support of a single transition kernel -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω : Type} [Fintype Ω] {q B g C : ℝ} {d : ℕ}
    {P : Law Ω} {X : Ω → ℝ} {J : Finset ℕ} {T : ℕ → Ω → Prop}

lemma anchor (hb : 64 ≤ B) {z y : ℝ} (hy : |y| ≤ B) :
    |(⌊z⌋:ℝ) - ⌊B*z+y⌋/B| ≤ 3 := by
  have hp : 0 < B := by linarith
  have he := abs_le.mp (round_err (B*z+y))
  have hr := abs_le.mp (round_err z)
  rw [abs_le,le_sub_comm,div_le_iff₀ hp,sub_le_comm,le_div_iff₀ hp]
  constructor <;> nlinarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

lemma nonempty_batch {F : Ω → ℝ} {f : Ω → ℤ} {v : ℤ} (h : batch P f F v ≠ 0) :
    ∃ x, 0 < P.w x ∧ f x = v := by
  by_contra! he
  apply h
  apply sum_eq_zero
  intro x _
  rcases (P.pos x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
  simp [he x hx]

lemma Offer.fresh_loc (h : Offer P q B X J T g C) (F : Ω → ℝ) (z : ℝ) (v : ℤ)
    (hv : fresh P B X F (B*z) v ≠ 0) : |(⌊z⌋:ℝ) - v/B| ≤ 3 := by
  obtain ⟨x,_,rfl⟩ := nonempty_batch hv
  apply anchor h.base
  rw [abs_mul,abs_of_pos (show 0 < B from by linarith [h.base])]
  exact mul_le_of_le_one_right (by linarith [h.base]) ((h.tiny _).trans (by norm_num))

lemma Offer.paired_loc (h : Offer P q B X J T g C) (F : Ω → ℝ) (d : ℕ) (x : Ω)
    (z : ℝ) (v : ℤ) (hv : paired P B X J F d x (B*z) v ≠ 0) :
    |(⌊z⌋:ℝ) - v/B| ≤ 3 := by
  obtain ⟨w,hw,rfl⟩ := nonempty_batch hv
  have hn : 0 < (P.given (seen B X J d) x).w w.1 :=
    pos_of_mul_pos_left hw (P.pos w.2)
  refine anchor h.base ((abs_add_le ..).trans ?_)
  have hp : 0 < B := by linarith [h.base]
  rw [abs_mul,abs_of_pos hp]
  linarith only [old_width h.full h.delays h.base h.tiny d x w.1 hn,
    mul_le_mul_of_nonneg_left (h.tiny w.2) hp.le,hp]

end
end Astra.Orders
