import Renyi.OCenter

/-! # Exact identities for the updated weighted histogram -/
open Finset Real Function
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) {B : ℝ} {d N : ℕ}

def ledger (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (T : ℕ → Ω → Prop)
    (g : ℝ) (N d m : ℕ) :=
  batch (P.iid (Fin N)) (slot B X m) (purse T g d m)

def freshPay (T : ℕ → Ω → Prop) (g : ℝ) (d : ℕ) (y : Ω) :=
  if d = 0 then prize T g 0 y else 1

lemma refresh (hb : 0 < B) (X : Ω → ℝ) (T : ℕ → Ω → Prop) (g : ℝ)
    (j : Fin N) (hd : d = 0 ∨ j.val < d) (v : ℤ) :
    ledger P B X T g N d (j.val+1) v = (P.iid (Fin N)).E (fun w =>
      purse T g d j.val w * fresh P B X (freshPay T g d) (B*front B X j.val w) v) := by
  rw [ledger,batch,← P.resample j]
  apply Law.cong
  intro w
  rw [fresh,batch,← P.mul]
  apply P.cong
  intro y
  have he : purse T g d (j.val+1) (update w j y) =
      purse T g d j.val w * freshPay T g d y := by
    rcases hd with rfl|hl
    · rw [purse_step T g (show j.val+0 = j.val from rfl),
        purse_free T g (by omega),update_self,freshPay,ite_eq_left rfl]
      rfl
    rw [purse_early T g hl,purse_free T g (by omega),freshPay,
      ite_eq_right (show d ≠ 0 by omega),mul_one]
  simp only [he,slot,front_fresh hb,mul_assoc]

lemma renew (hp : P.Full) (hb : 0 < B) (X : Ω → ℝ) (J : Finset ℕ)
    (T : ℕ → Ω → Prop) (g : ℝ) {i j : Fin N} (hi : i.val+d=j.val)
    (hd : 0 < d) (v : ℤ) :
    ledger P B X T g N d (j.val+1) v = (P.iid (Fin N)).E (fun w =>
      purse T g d j.val w * paired P B X J (prize T g d) d (w i) (B*front B X j.val w) v) := by
  rw [ledger,batch,← P.resample j,← resample_partial P hp i (seen B X J d)]
  apply Law.cong
  intro w
  rw [paired,batch,Law.prod_E,← Law.mul]
  apply Law.cong
  intro y
  rw [← P.mul]
  apply P.cong
  intro z
  have hn : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have he : purse T g d (j.val+1) (update (update w i y) j z) =
      purse T g d j.val w * prize T g d y := by
    rw [purse_step T g hi,purse_free T g (by omega),purse_free T g hi.ge,
      update_of_ne hn,update_self]
    rfl
  simp only [he,slot,front_pair hb X hi hd,mul_assoc]

end
end Astra.Orders
