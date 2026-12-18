import Renyi.FWindow

/-! # Few scales in the union force a saving in many fresh blocks -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β δ ζ : ℝ}
    {n M J N r : ℕ} {S : Test A β δ}

lemma half_arith {e n r N P B s D M ζ : ℝ} (he : 0 < e) (hn : 0 < n)
    (hr : 0 < r) (hN : 0 ≤ N) (hd : 0 ≤ D)
    (h1 : r*(N-P)*(e*n) ≤ B*(e*n)+2*(r*s))
    (h2 : e*B ≤ 2*D*s) (hs : s ≤ ζ*N*M)
    (ha : 8*D*ζ*M ≤ e*r) (hb : 8*ζ*M ≤ e*n) : N/2 ≤ P := by
  have hx := mul_le_mul_of_nonneg_right h2 hn.le
  have hy := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*D*n+2*r by positivity)
  have hu := mul_le_mul_of_nonneg_right ha (show 0 ≤ N*n by positivity)
  have hv := mul_le_mul_of_nonneg_right hb (show 0 ≤ N*r by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < r*e*n by positivity)
  linarith only [h1,hx,hy,hu,hv]

namespace Window
variable (W : Window S n r M J) (x : Fin N → Word α M)
def passes (s : Finset ℕ) := ∑ i, flag (W.pass s i (x i))
def difficult (s : Finset ℕ) (a : Fin N × Fin (r+1)) :=
  ¬ S.thin n M J s (origin M a.1.val a.2.val)

include W in
lemma few_difficult (s : Finset ℕ) :
    S.T.ε * ∑ a : Fin N × Fin (r+1), flag (difficult (S := S) (n := n)
      (M := M) (J := J) s a) ≤ 2*S.cap*s.card := by
  let b := univ.filter (difficult (S := S) (n := n) (M := M) (J := J)
    (N := N) (r := r) s)
  let k := fun a : b => origin M a.val.1.val a.val.2.val
  have hk : Function.Injective k := (W.origin_inj N).comp Subtype.val_injective
  have hh := S.mask W.length W.later W.resolved W.gap k hk (s := s)
    (fun a => (mem_filter.mp a.property).2)
  rw [Fintype.card_coe] at hh
  rw [sum_flags]
  exact hh

lemma fail (s : Finset ℕ) (a : Fin N × Fin (r+1)) :
    (1-flag (W.pass s a.1 (x a.1)))*(S.T.ε*n) ≤
      flag (difficult (S := S) (n := n) (M := M) (J := J) s a)*(S.T.ε*n) +
        2*((W.times x a.1 a.2 \ s).card:ℝ) := by
  have hp := S.T.hpε
  by_cases h : W.pass s a.1 (x a.1)
  · rw [flag_true h,sub_self,zero_mul]
    exact add_nonneg (mul_nonneg (flag_nonneg _) (by positivity)) (by positivity)
  rw [flag_false h,sub_zero,one_mul]
  by_cases hh : S.thin n M J s (origin M a.1.val a.2.val)
  · have he : ¬S.allowed M J s (origin M a.1.val a.2.val)
        ((W.cut a.2).read (x a.1)) := fun he => h ⟨a.2,hh,he⟩
    unfold Test.allowed at he
    rw [W.outside]
    exact (show S.T.ε*n ≤ 2*_ by linarith only [not_le.mp he]).trans
      (le_add_of_nonneg_left (mul_nonneg (flag_nonneg _) (by positivity)))
  rw [difficult,flag_true hh,one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma aggregate (s : Finset ℕ)
    (h : ∑ a : Fin N × Fin (r+1), (W.times x a.1 a.2 \ s).card ≤ (r+1)*s.card) :
    (r+1:ℝ)*(N-W.passes x s)*(S.T.ε*n) ≤
      (∑ a : Fin N × Fin (r+1), flag (difficult (S := S) (n := n)
        (M := M) (J := J) s a))*(S.T.ε*n)+2*((r+1:ℝ)*s.card) := by
  have h1 := sum_le_sum (s := univ) (fun a _ => W.fail x s a)
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at h1
  have he : ∑ a : Fin N × Fin (r+1), (1-flag (W.pass s a.1 (x a.1))) =
      (r+1:ℝ)*(N-W.passes x s) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
      sum_sub_distrib,Nat.cast_add,Nat.cast_one,mul_one,passes]
  rw [he] at h1
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact_mod_cast h

lemma alternative (ha : 8*S.cap*ζ*M ≤ S.T.ε*(r+1)) (hb : 8*ζ*M ≤ S.T.ε*n) :
    (∃ v : Fin N → Fin (r+1), ζ*N*M ≤ ((W.allTimes x v).card:ℝ)) ∨
    ∃ s ⊆ range (N*M+J), (s.card:ℝ) ≤ ζ*N*M ∧ (N:ℝ)/2 ≤ W.passes x s := by
  obtain ⟨v,hv⟩ := select (W.times x)
  rw [Fintype.card_fin] at hv
  rcases le_total (ζ*N*M) ((W.allTimes x v).card:ℝ) with h|h
  · exact Or.inl ⟨v,h⟩
  exact Or.inr ⟨_,W.span x v,h,half_arith S.T.hpε (Nat.cast_pos.mpr W.pos)
    (by positivity) (Nat.cast_nonneg _) S.cap_pos.le (W.aggregate x _ hv)
    (W.few_difficult _) h ha hb⟩

end Window
end
end Astra.Free
