import Renyi.OTransition

/-! # Iterating the weighted histogram with a fixed delay -/
open Finset Real Function
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] {B q g C a : ℝ} {N d : ℕ}
    {P : Law Ω} {X : Ω → ℝ} {J : Finset ℕ} {T : ℕ → Ω → Prop}

lemma carry {Λ : Type} [Fintype Λ] (Q : Law Λ) {F : Λ → ℝ} {c : Λ → ℤ}
    (hf : ∀ w, 0 ≤ F w) (hq : 1 < q) (hc : 0 < C)
    (ha : Budget q (batch Q c F) a)
    {M : Λ → ℤ → ℝ} (hm : ∀ w i, 0 ≤ M w i) (hb : ∀ w, Budget q (M w) C)
    (hloc : ∀ w i, M w i ≠ 0 → |(c w:ℝ)-i/B| ≤ 3) :
    Budget q (fun i => Q.E fun w => F w*M w i) ((7^(q-1)*C)*a) := by
  have ha' : Budget q (pile (fun w => Q.w w * F w) c) a := by rw [pile_batch]; exact ha
  have he := rows hq (fun w => mul_nonneg (Q.pos w) (hf w)) ha' hm hc.le hb
    (z := fun i => i/B) (by norm_num) hloc
  simp only [mul_assoc,show (2*3+1:ℝ)=7 by norm_num] at he
  rw [show 7^(q-1)*C*a = 7^(q-1)*(a*C) by ring]
  exact he

lemma Offer.next (h : Offer P q B X J T g C) {j : Fin N}
    (ha : Budget q (ledger P B X T g N d j.val) a) :
    Budget q (ledger P B X T g N d (j.val+1)) ((7^(q-1)*C)*a) := by
  have hb : 0 < B := by linarith [h.base]
  by_cases hd : d = 0 ∨ j.val < d
  · rw [funext (refresh P hb X T g j hd)]
    let M := fun w : Fin N → Ω => fresh P B X (freshPay T g d) (B*front B X j.val w)
    have hM (w) (v) : 0 ≤ M w v := by
      apply batch_nn
      intro y
      unfold freshPay prize
      split <;> positivity
    have he (w) : Budget q (M w) C := by
      by_cases hz : d = 0
      · have he : freshPay T g d = prize T g 0 := funext fun _ => ite_eq_left hz
        simpa only [M,he] using h.now (B*front B X j.val w)
      have he : freshPay T g d = fun _ => 1 := funext fun _ => ite_eq_right hz
      simpa only [M,he] using h.plain (B*front B X j.val w)
    exact carry (P.iid (Fin N)) (c := slot B X j.val)
      (fun _ => (purse_pos T g d j.val _).le) h.order h.pos ha hM he
      (fun w v => h.fresh_loc _ (front B X j.val w) v)
  push Not at hd
  let i : Fin N := ⟨j.val-d,by omega⟩
  have hi : i.val+d = j.val := Nat.sub_add_cancel hd.2
  have hd' : 0 < d := Nat.pos_of_ne_zero hd.1
  rw [funext (renew P h.full hb X J T g hi hd')]
  let M := fun w : Fin N → Ω =>
    paired P B X J (prize T g d) d (w i) (B*front B X j.val w)
  have hM (w) (v) : 0 ≤ M w v := batch_nn _ _ (fun _ => (exp_pos _).le) v
  exact carry (P.iid (Fin N)) (c := slot B X j.val)
    (fun _ => (purse_pos T g d j.val _).le) h.order h.pos ha hM
    (fun w => h.later d hd' (w i) _) (fun w v => h.paired_loc _ d (w i) (front B X j.val w) v)

lemma Offer.ledger_bound (h : Offer P q B X J T g C) (N d : ℕ) :
    Budget q (ledger P B X T g N d N) ((7^(q-1)*C)^N) := by
  suffices ∀ j ≤ N, Budget q (ledger P B X T g N d j) ((7^(q-1)*C)^j) from this _ le_rfl
  intro j hj
  induction j with
  | zero =>
    have hh : ledger P B X T g N d 0 = fun v => flag (0 = v) := by
      ext v
      simp [ledger,batch,purse_initial,slot,front_zero]
    rw [hh,pow_zero]
    exact point h.order _
  | succ j ih =>
    rw [pow_succ']
    exact h.next (j := ⟨j,hj⟩) (ih (by omega))

end
end Astra.Orders
