import Renyi.FCharge
import Renyi.SqCode

/-!
# Predict a tuple of symbols from its sum

Two precisions are used. A large residual is important for deciding where
to pay for the code. The finer residual is used only to decode one
exceptional coordinate. In particular the alphabet size of the code does
not depend on the finer precision.
-/

open Finset Real
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω A : Type} {m : ℕ}

def total (m : ℕ) (r : Ω → ℝ) (x : Fin m → Ω) := ∑ i, r (x i)
def alert (m : ℕ) (r : Ω → ℝ) (x : Fin m → Ω) := 1/8 ≤ |total m r x|
def someOn (m : ℕ) (a : Ω → Prop) (x : Fin m → Ω) := ∃ i, a (x i)
def code (u : ℝ) (r : Ω → ℝ) (x : Ω) := symb u (r x)
def border (u w : ℝ) (r : Ω → ℝ) (a : Ω → Prop) (x : Ω) :=
  a x ∧ near u w (r x)
def guess (u : ℝ) (r v : Ω → ℝ) (a : Ω → Prop) (i : Fin m) (x : Fin m → Ω) :=
  if a (x i) then symb u (total m v x + (r (x i) - v (x i))) else 0

variable {r v : Ω → ℝ} {u w : ℝ} {a b e : Ω → Prop} {x : Fin m → Ω}

lemma small_total (t : ℝ) (h : ∀ i, m * |r (x i)| ≤ t) (ht : 0 ≤ t) :
    |total m r x| ≤ t := by
  cases m with
  | zero => simpa [total] using ht
  | succ m =>
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hm : 0 < ((m+1:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hm
    rw [mul_sum]
    exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

lemma small_rest (i : Fin m) (t : ℝ) (h : ∀ k, k ≠ i → m * |r (x k)| ≤ t) (ht : 0 ≤ t) :
    |total m r x - r (x i)| ≤ t := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by have := i.isLt; omega)
  rw [total,← sum_erase_eq_sub (mem_univ i)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sum]
  refine (sum_le_sum (fun k hk => h k (mem_erase.mp hk).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ht
  exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))

lemma default_ok (hu : Good u) (i : Fin m) (h : m * |r (x i)| ≤ 1/16) :
    code u r (x i) = 0 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := i.isLt; omega)
  apply symb_of_close hu
  rw [Int.cast_zero,sub_zero]
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (abs_nonneg _) hm).trans h) (by norm_num)

lemma alert_error (hr : ∀ y, ¬a y → ¬e y → m * |r y| ≤ 1/16)
    (h : ¬someOn m a x ∧ alert m r x) : someOn m e x := by
  by_contra hn
  have hh := small_total (r := r) (x := x) (1/16)
    (fun i => hr _ (fun ha => h.1 ⟨i,ha⟩) (fun he => hn ⟨i,he⟩)) (by norm_num)
  exact (by norm_num : ¬(1:ℝ)/8 ≤ 1/16) (h.2.trans hh)

lemma quiet_error (hu : Good u) (i : Fin m)
    (hr : ∀ y, ¬a y → ¬e y → m * |r y| ≤ 1/16)
    (h : (¬someOn m a x ∧ ¬alert m r x) ∧ code u r (x i) ≠ 0) :
    ∃ j k, j ≠ k ∧ e (x j) ∧ e (x k) := by
  have he : e (x i) := by
    by_contra hn
    exact h.2 (default_ok hu i (hr _ (fun ha => h.1.1 ⟨i,ha⟩) hn))
  by_contra hn
  have hh := small_rest (r := r) (x := x) i (1/16)
    (fun k hk => hr _ (fun ha => h.1.1 ⟨k,ha⟩) (fun h' => hn ⟨k,i,hk,h',he⟩)) (by norm_num)
  apply h.2
  apply symb_of_close hu
  rw [Int.cast_zero,sub_zero]
  have ht : |total m r x| < 1/8 := lt_of_not_ge h.1.2
  have hb := abs_sub_le (r (x i)) (total m r x) 0
  rw [sub_zero,sub_zero,abs_sub_comm (r (x i))] at hb
  linarith

lemma active_error (hu : Good u) (hw : 0 < w) (i : Fin m)
    (hr : ∀ y, ¬a y → ¬b y → m * |r y| ≤ 1/16)
    (hv : ∀ y, ¬b y → m * |v y| ≤ w)
    (h : someOn m a x ∧ code u r (x i) ≠ guess u r v a i x) :
    someOn m (border u w r a) x ∨ (∃ j k, j ≠ k ∧ a (x j) ∧ b (x k)) := by
  by_cases hn : someOn m (border u w r a) x
  · exact Or.inl hn
  right
  by_contra hd
  apply h.2
  unfold guess
  split
  next ha =>
    have hh := small_rest (r := v) (x := x) i w
      (fun k hk => hv _ fun hb => hd ⟨i,k,hk.symm,ha,hb⟩) hw.le
    apply symb_stable (u := w)
    · rw [show r (x i) - (total m v x + (r (x i) - v (x i))) =
          -(total m v x - v (x i)) by ring,abs_neg]
      exact hh
    have hg : 2*w < gap (r (x i)+u) := lt_of_not_ge fun he => hn ⟨i,ha,he⟩
    linarith
  next ha =>
    obtain ⟨j,hj⟩ := h.1
    have hji : j ≠ i := fun h => ha (h ▸ hj)
    exact default_ok hu i (hr _ ha (fun hb => hd ⟨j,i,hji,hj,hb⟩))

end
end Astra.Free
