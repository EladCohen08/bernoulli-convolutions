import Renyi.SqTrackBlock

/-! # Changing one block of a partially revealed sum -/
open Real Finset Function
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} {B : ℝ} {X : Ω → ℝ} {J : Finset ℕ} {d j T : ℕ} {z : ℝ}

lemma balance_update (hb : 0 < B) (d : ℕ) (z : ℝ) (x : Fin T → Ω) {i : Fin T}
    (hi : i.val ≤ j) (y : Ω) :
    balance B X J d z j (update x i y) = balance B X J d z j x +
      B^(j-i.val) * (held B X J d j i.val y - held B X J d j i.val (x i)) := by
  have he (t : Fin T) :
      B⁻¹^t.val * held B X J d j t.val (update x i y t) =
      B⁻¹^t.val * held B X J d j t.val (x t) +
      if t = i then B⁻¹^i.val * (held B X J d j i.val y - held B X J d j i.val (x i)) else 0 := by
    by_cases ht : t = i
    · subst t; rw [update_self,ite_eq_left rfl]; ring
    rw [update_of_ne ht,ite_eq_right ht,add_zero]
  unfold balance
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [inv_pow,pow_sub₀ _ hb.ne' hi]
  ring

lemma balance_same (x : Fin T → Ω) {i : Fin T} (y : Ω)
    (he : held B X J d j i.val y = held B X J d j i.val (x i)) :
    balance B X J d z j (update x i y) = balance B X J d z j x := by
  have hh (r : Fin T) : held B X J d j r.val (update x i y r) = held B X J d j r.val (x r) := by
    by_cases h : r = i
    · subst r; rw [update_self]; exact he
    rw [update_of_ne h]
  simp only [balance,hh]

def target (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (z : ℝ)
    (j : Fin T) (x : Fin T → Ω) :=
  held B X J d j.val j.val (x j) - balance B X J d z j.val x

lemma check_fresh (hJ : Delays B X J) (hb : 64 ≤ B) (hx : ∀ x, |X x| ≤ 1/512)
    (d : ℕ) (z : ℝ) (j : Fin T) (x : Fin T → Ω) (y : Ω) :
    check B X J d z j.val (update x j y) ≤ hit B (X y - target B X J d z j x) := by
  have h : 1 < B := by linarith
  have h0 : 0 < B := by linarith
  have he : B*|held B X J d j.val j.val y-X y| ≤ 1/128 := by
    rw [held,ite_eq_right (lt_irrefl _)]
    split
    · next hj =>
      exact (mul_le_mul_of_nonneg_right (le_self_pow₀ h.le (by omega : d ≠ 0))
        (abs_nonneg _)).trans (approx_error hJ h hx d y)
    rw [sub_self,abs_zero,mul_zero]; norm_num
  apply flag_mono
  intro hu
  rw [balance_update h0 d z x le_rfl,Nat.sub_self,pow_zero,one_mul] at hu
  let t := target B X J d z j x
  have hu' : B * |held B X J d j.val j.val y-t| ≤ 1/16 := by
    unfold t target
    rw [show held B X J d j.val j.val y -
      (held B X J d j.val j.val (x j) - balance B X J d z j.val x) =
      balance B X J d z j.val x + (held B X J d j.val j.val y-held B X J d j.val j.val (x j))
      by ring]
    exact hu
  rw [abs_sub_comm] at he
  apply (mul_le_mul_of_nonneg_left (abs_sub_le (X y) (held B X J d j.val j.val y) t) h0.le).trans
  linarith only [he,hu']

lemma check_pair (hJ : Delays B X J) (hb : 64 ≤ B) (hx : ∀ x, |X x| ≤ 1/512)
    (z : ℝ) {i j : Fin T} (hd : 0 < d) (hij : i.val+d = j.val) (x : Fin T → Ω) (y v : Ω) :
    check B X J d z j.val (update (update x i y) j v) ≤
    hit B (B^d * X y + (-(B^d * X (x i)) - target B X J d z j x) + X v) := by
  have hi : i.val < j.val := by omega
  apply (check_fresh hJ hb hx d z j (update x i y) v).trans_eq
  unfold target
  rw [update_of_ne (ne_of_gt (show i < j from hi)),balance_update (by linarith) d z x hi.le y,
    show j.val-i.val = d by omega]
  simp only [held,ite_eq_right (not_lt.mpr hi.le),hij,lt_self_iff_false,ite_false]
  congr 1
  ring

end
end Astra.Square.Delay
