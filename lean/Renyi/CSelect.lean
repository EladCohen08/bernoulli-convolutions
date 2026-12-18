import Renyi.CChunks

/-! # Choosing the period while preserving both strict inequalities -/
open Real MeasureTheory Filter Finset
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet)
open Orders (Grouping)
open Renyi (H h)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : Alphabet α} {l q : ℝ} {n : ℕ}

lemma one_piece (C : Grouping A l n) (r : ℝ) (hq : 1 < q) :
    h C.A r q ≤ H A l q n := by
  have hv : Many.val C.A 1 r = Many.val C.A 1 (l^n) := by
    funext x
    simp [Many.val,Many.term]
  have hs := Renyi.rate_le_block C.A r hq 1
  rw [Nat.cast_one,one_mul,H,Renyi.Z,Renyi.atoms,Renyi.weight,hv] at hs
  have he := Orders.grouped_Z C hq 1
  rw [mul_one] at he
  rw [H,he]
  exact hs

theorem choose_period (hβ : Escapes l⁻¹) (hb : 1 < l⁻¹)
    (hq : 1 < q) (hg : 2*log l⁻¹ < h A l q) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ n ≤ 2 ∧ Escapes (l^(m+m+n))⁻¹ ∧
    ∀ B : Grouping A l m, log (l^(m+m+n))⁻¹ < h B.A (l^(m+m+n)) q := by
  let K := max (H A l q 1) (H A l q 2)
  let t := h A l q - 2*log l⁻¹
  have ht : 0 < t := sub_pos.mpr hg
  obtain ⟨j,hj⟩ := exists_nat_gt (K/t)
  let m := j+1
  have hm : 0 < m := Nat.succ_pos j
  obtain ⟨n,hn,he⟩ : ∃ n : ℕ, (n = 1 ∨ n = 2) ∧ Escapes (l⁻¹^(m+m+n)) := by
    rcases hβ.consecutive hb (Nat.succ_pos (m+m)) with he|he
    · exact ⟨1,Or.inl rfl,he⟩
    exact ⟨2,Or.inr rfl,he⟩
  have hn0 : 0 < n := by omega
  refine ⟨m,n,hm,hn0,by omega,by rwa [← inv_pow],fun B => ?_⟩
  obtain ⟨C⟩ := Orders.grouping A l hn0
  obtain ⟨D⟩ := Orders.grouping A l (show 0 < m+m by omega)
  obtain ⟨E⟩ := Orders.grouping A l (show 0 < m+m+n by omega)
  have hc : h C.A (l^(m+m+n)) q ≤ K := by
    refine (one_piece C _ hq).trans ?_
    rcases hn with rfl|rfl
    · apply le_max_left
    apply le_max_right
  have he' := joined_bound B C D E hm q hq
  have hlt : K < ((m+m+n:ℕ):ℝ)*t :=
    (div_lt_iff₀ ht).mp (hj.trans_le (by exact_mod_cast (show j ≤ m+m+n by unfold m; omega)))
  rw [← inv_pow,Real.log_pow]
  unfold t at hlt
  linarith only [hc,he',hlt]

end
end Astra.Regularity
#print axioms Astra.Regularity.choose_period
