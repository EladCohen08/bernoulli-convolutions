import Renyi.GSurplus
import Renyi.LVariational

/-! # Recovering Shannon surplus at finite resolution -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet val)
variable {α Ω I : Type} [Fintype Ω] [Fintype α] {A : Alphabet α} {β l q χ : ℝ}

lemma shannon (P : Law Ω) (hp : P.Full) (c : Ω → I)
    (hq : 1 < q) : -(q-1)*P.H c ≤ log (en P c q) := by
  have hh := Low.jensen_log P
    (fun x => rpow_pos_of_pos (P.cell_pos hp c x) (q-1)) (en_pos P c q) (en_cell P c hq).ge
  refine le_trans (le_of_eq ?_) hh
  rw [Law.H,← P.mul]
  apply P.cong
  intro x
  rw [Law.info,log_rpow (P.cell_pos hp c x)]
  ring

lemma Surplus.fine (hq : 1 < q) (h : Surplus A l q χ) :
    ∃ H : ℝ, χ < H ∧ Many.Fine A l H := by
  obtain ⟨C,ε,_,he,hu⟩ := h
  have hx := sub_pos.mpr hq
  refine ⟨χ+ε/(q-1),lt_add_of_pos_right _ (by positivity),C,?_⟩
  filter_upwards [hu] with n hn t ht
  have ht' : exp (C*n) ≤ 2^t := by
    simpa only [mul_comm (t:ℝ),log_power (by norm_num : (0:ℝ)<2) t] using exp_le_exp.mpr ht
  let P := wordLaw A n
  let c := digit (2^t) (val A n l)
  have h1 := (shannon P (Many.positive A n) c hq).trans
    (log_le_log (en_pos _ _ _) (hn _ ht'))
  rw [log_exp] at h1
  change (n:ℝ)*(χ+ε/(q-1)) ≤ P.H c
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc,mul_comm (q-1),mul_assoc,mul_add,mul_div_cancel₀ _ hx.ne']
  linarith only [h1]

theorem fine (A : Alphabet α) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Many.rate A β⁻¹) :
    ∃ H : ℝ, log β < H ∧ Many.Fine A β⁻¹ H := by
  have hu := inv_lt_one_of_one_lt₀ hb
  have hl : 0 < β⁻¹ := by positivity
  obtain ⟨C,s,hC,hk⟩ := Renyi.real_lists A hl hu ha.inv
  obtain ⟨r,hr,_,hrg⟩ := Renyi.order_from_Shannon A β⁻¹ hl (Renyi.poly_cheap A hC hk)
    (by norm_num : (1:ℝ) < 2) hh
  exact Surplus.fine hr (surplus A hb ha hp hs hr hrg)

end
end Astra.Resolution
