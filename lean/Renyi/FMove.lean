import Renyi.FPulse

/-! # Effect of changing one earlier block at a given time -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r : ℕ} {S : Test A β δ} {W : Window S n r M J}

def old (A : Alphabet α) (β : ℝ) (l : ℕ) (x : Fin N → Word α M) :=
  β^M * front (β^M) (block A β M) l x

namespace Schedule
variable {V : Schedule W N} {i : Fin N} {t d l : ℕ}
  {x : Fin N → Word α M} {y : Word α n}

lemma factor (h : V.prior i t) (hl : t < (l+1)*M) (hd : t+d = (l+1)*M) :
    β^M*(β^M)^(l-i.val)*β⁻¹^(V.v i).val = β^d*β^(V.age i t) := by
  have he := time_eq h
  unfold start origin at he
  have hi := earlier h hl
  have hm := Nat.mul_sub_right_distrib l i.val M
  have hn := Nat.mul_le_mul_right M hi.le
  rw [Nat.succ_mul] at hd
  have hh : M + M*(l-i.val) = d + V.age i t + (V.v i).val := by
    rw [Nat.mul_comm M]
    omega
  have hb : 0 < β := by linarith [S.hb]
  rw [← pow_mul,inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity)]
  rw [← pow_add,← pow_add,← pow_add,hh]

lemma move (h : V.prior i t) (hl : t < (l+1)*M) (hd : t+d = (l+1)*M)
    (x : Fin N → Word α M) (y : Word α n) :
    old A β l (V.renew i x y) = old A β l x +
      β^d * (β^(V.age i t) * block A β n y -
        β^(V.age i t) * block A β n ((V.piece i).read (x i))) := by
  have hi := earlier h hl
  have hb : 0 < β := by linarith [S.hb]
  rw [old,renew,front_change (by positivity : 0 < β^M) _
    (Nat.add_sub_of_le hi.le) (Nat.sub_pos_of_lt hi),Cut.change,
    add_sub_cancel_left,old,mul_add]
  congr 1
  rw [← mul_assoc,← mul_assoc,factor h hl hd]
  ring

lemma moves_little (h : V.prior i t) (hl : t < (l+1)*M) (hd : t+d = (l+1)*M)
    (hy : 0 < (V.cond i t x).w y) :
    |old A β l (V.renew i x y)-old A β l x| ≤ β^d := by
  have hb : 0 < β := by linarith [S.hb]
  have he : V.view i t y = V.view i t ((V.piece i).read (x i)) :=
    given_eq (full_word A n) hy
  rw [move h hl hd,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < β^d)]
  apply mul_le_of_le_one_right (by positivity)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < β^(V.age i t))]
  exact grid_close he

lemma hit (h : V.lit i t x) (hl : t < (l+1)*M) (hd : t+d = (l+1)*M)
    {u : ℝ} (hu : u ≤ S.T.ξ*β^d) (z : ℝ) :
    (V.cond i t x).pr (fun y => |old A β l (V.renew i x y)-z| ≤ u) ≤
      1-exp (-S.T.L) := by
  let a := β^(V.age i t) * block A β n ((V.piece i).read (x i))
  let c := a + (z-old A β l x)/β^d
  have hb : 0 < β := by linarith [S.hb]
  have hp : 0 < β^d := by positivity
  refine le_trans (prob_le (V.cond i t x) ?_) (h.2 c)
  intro y hy
  unfold within
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  have he : (β^(V.age i t)*block A β n y - c)*β^d = old A β l (V.renew i x y)-z := by
    rw [move h.1 hl hd]
    unfold c a
    field_simp
    ring
  rw [he]
  exact hy.trans hu

end Schedule
end
end Astra.Free
