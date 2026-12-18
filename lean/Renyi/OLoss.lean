import Renyi.OLedger

/-! # A repeated loss in energy, uniform in the largest delay -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] {B q g C : ℝ} {H K : ℕ}
    {P : Law Ω} {X : Ω → ℝ} {J : Finset ℕ} {T : ℕ → Ω → Prop}

lemma Offer.loss (h : Offer P q B X J T g C) (hh : ∀ d ∈ J, d ≤ H) (hk : J.card ≤ K) :
    (exp (g*H/K))^q * en (P.iid (Fin (H+H))) (slot B X (H+H)) q ≤
      (K:ℝ)^q * (7^(q-1)*C)^(H+H) := by
  let N := H+H
  let u := fun d => ledger P B X T g N d N
  let Q := P.iid (Fin N)
  have hn (d : ℕ) (_ : d ∈ J) (i : ℤ) : 0 ≤ u d i :=
    batch_nn Q _ (fun _ => (purse_pos ..).le) i
  have hb := blend (w := fun _ => 1) h.order.le (fun _ _ => zero_le_one)
    hn (fun d _ => h.ledger_bound N d)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hb
  have hz (v : ℤ) : exp (g*H/K) * hist Q (slot B X N) v ≤ ∑ d ∈ J, u d v := by
    unfold u ledger batch hist Law.pr
    rw [← Law.sumE,← Q.mul]
    apply Q.mono
    intro w
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (purse_pay h.covers hh hk ⟨0,h.delays.zero⟩ h.pay.le w)
      (flag_nonneg _)
  have hp : 0 ≤ (7^(q-1)*C)^(H+H) := by have := h.pos; positivity
  have hq := zero_lt_one.trans h.order
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rpow_le_rpow
    (by positivity : (0:ℝ) ≤ J.card) (by exact_mod_cast hk) hq.le) hp)
  unfold en
  rw [mul_sum]
  refine (sum_le_sum fun i _ => ?_).trans (hb _)
  rw [← mul_rpow (exp_pos _).le (hist_nn _ _ i)]
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (hist_nn ..)) (hz i) hq.le

end
end Astra.Orders
