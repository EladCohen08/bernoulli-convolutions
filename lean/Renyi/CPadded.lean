import Renyi.CWhole

/-! # Prefix lists for periodically sampled series

Insert zeroes after each block of m digits. A list that works for all
continuations still works for continuations with prescribed gaps.
-/
open Real MeasureTheory Filter Finset
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet Word ListBound)
open Orders (Grouping)
open Renyi (H h)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : Alphabet α} {l K : ℝ} {m k : ℕ} (B : Grouping A l m)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma insert_zeroes (A : Alphabet α) (l : ℝ) {j : ℕ} (v : Word α j) (r : ℕ) :
    ∃ w : Word α (r+j), Many.val A (r+j) l w = l^r * Many.val A j l v := by
  refine ⟨Fin.append (fun _ : Fin r => A.left) v,?_⟩
  rw [Many.append_value]
  simp [Many.val,Many.term,A.zero]

omit [MeasurableSingletonClass α] in
lemma padded_range (hk : m ≤ k) (n : ℕ) :
    ∃ L : ℕ, ∃ c : ℝ, ∀ y : Word (Word α m) n,
      ∃ v : Word α L, Many.val A L l v = c+B.b*Many.val B.A n (l^k) y := by
  induction n with
  | zero => exact ⟨0,0,fun _ => ⟨fun _ => A.left,by simp [Many.val]⟩⟩
  | succ n ih =>
    obtain ⟨L,c,Hc⟩ := ih
    refine ⟨m+(k-m+L),B.c+l^k*c,fun y => ?_⟩
    obtain ⟨v,hv⟩ := Hc (fun i => y i.succ)
    obtain ⟨w,hw⟩ := insert_zeroes A l v (k-m)
    refine ⟨Fin.append (y 0) w,?_⟩
    have he : Many.val B.A (n+1) (l^k) y = B.A.d (y 0) +
        l^k*Many.val B.A n (l^k) (fun i => y i.succ) := by
      rw [Many.val,Fin.sum_univ_succ,Many.val,mul_sum]
      simp only [Many.term,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,pow_succ']
      simp only [mul_assoc]
    rw [Many.append_value,B.digits,hw,hv,he,← mul_assoc (l^m),← pow_add,Nat.add_sub_of_le hk]
    ring

omit [MeasurableSingletonClass α] in
lemma padded_list (hk : m ≤ k) (hL : ListBound A l (Many.val A m l) K) :
    ListBound B.A (l^k) (Many.val B.A 1 (l^k)) K := by
  intro n t
  obtain ⟨L,c,Hc⟩ := padded_range B hk n
  obtain ⟨S,hS,hs⟩ := hL (k-m+L) (B.c+l^k*c+B.b*t)
  refine ⟨S.image (fun z => (z-B.c)/B.b),(Nat.cast_le.mpr card_image_le).trans hS,
    fun u y h => mem_image.mpr ⟨Many.val A m l (u 0),?_,?_⟩⟩
  · obtain ⟨v,hv⟩ := Hc y
    obtain ⟨w,hw⟩ := insert_zeroes A l v (k-m)
    refine hs (u 0) w ?_
    have he : Many.val B.A 1 (l^k) u = B.A.d (u 0) := by simp [Many.val,Many.term]
    rw [he,pow_one] at h
    rw [B.digits,hw,hv,← mul_assoc (l^m),← pow_add,Nat.add_sub_of_le hk,← h]
    ring
  rw [B.digits,add_sub_cancel_left,mul_div_cancel_left₀ _ B.pos.ne']
  simp [Many.val,Many.term]

theorem padded_rate (hk : m ≤ k) (hl : 0 < l) (hK : 0 < K)
    (hL : ListBound A l (Many.val A m l) K) {q : ℝ} (hq : 1 < q) :
    m * h A l q - log K ≤ h B.A (l^k) q := by
  have he := (Renyi.rate_bounds _ _ (pow_pos hl k) hq (by decide : 0 < 1) hK
    (padded_list B hk hL)).1
  have hv : Many.val B.A 1 (l^k) = Many.val B.A 1 (l^m) := by
    funext x
    simp [Many.val,Many.term]
  rw [Nat.cast_one,one_mul,H,Renyi.Z,Renyi.atoms,Renyi.weight,hv] at he
  have hh := Orders.grouped_Z B hq 1
  rw [mul_one] at hh
  refine le_trans (sub_le_sub (Renyi.rate_le_block A l hq m) le_rfl) ?_
  rw [H,hh]
  exact he

end
end Astra.Regularity
#print axioms Astra.Regularity.padded_rate
