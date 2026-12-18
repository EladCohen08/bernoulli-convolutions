import Renyi.SqBands

/-! # The block scales of finite random series with arbitrary real digits -/
open NumberField Height Real Finset IntermediateField
open scoped Classical
namespace Astra.Square
noncomputable section

namespace Scales

variable {ι : Type} (L : IntermediateField ℚ ℝ) [NumberField L] (x : L)

def indicator (a b : ι) : L := if b = a then 1 else 0

lemma diff_height {C : ℝ} (d : ι → L) (hb : ∀ i j, logHeight₁ (d i - d j) ≤ C)
    (n : ℕ) (u v : Fin n → ι) :
    logHeight₁ (Many.Gaps.diff d x n u v) ≤ (totalWeight L * log 2 + logHeight₁ x + C) * n := by
  induction n with
  | zero => simp [Many.Gaps.diff]
  | succ n ih =>
    rw [Many.Gaps.front,Nat.cast_succ]
    apply (logHeight₁_add_le _ _).trans
    have ht := ih (fun i => u i.succ) (fun i => v i.succ)
    have he := (logHeight₁_mul_le x _).trans (add_le_add le_rfl ht)
    linarith only [hb (u 0) (v 0),he]

variable [Fintype ι]
omit [NumberField L] in
lemma diff_form (z : ι → ℝ) {β : ℝ} (hx : (x:ℝ) = β⁻¹) (n : ℕ) (u v : Fin n → ι) :
    series β z n u - series β z n v =
      form L univ z (fun a => Many.Gaps.diff (indicator L a) x n u v) := by
  unfold series form
  change _ = ∑ a, L.val (Many.Gaps.diff (indicator L a) x n u v) * z a
  simp only [Many.Gaps.diff,map_sum,map_mul,map_pow,map_sub,sum_mul]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : L.val x = β⁻¹ := hx
  simp [indicator,h,mul_sub,sub_mul,ite_mul,mul_ite,sum_sub_distrib]

theorem block_delays [Nonempty ι] {β : ℝ}
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) :
    ∃ K : ℕ, ∀ z : ι → ℝ, ∀ n : ℕ, 0 < n → ∃ J, J.card ≤ K ∧ Delays (β^n) (series β z n) J := by
  let K := ℚ⟮β⁻¹⟯
  let y : K := ⟨β⁻¹,mem_adjoin_simple_self ℚ _⟩
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional ha.inv.isIntegral
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨M,hM⟩ := (Set.finite_range (fun a : ι × ι × ι =>
    logHeight₁ (indicator K a.1 a.2.1 - indicator K a.1 a.2.2))).bddAbove
  let C := totalWeight K * log 2 + logHeight₁ y + M
  obtain ⟨k,hk⟩ := delays_from_coeff (ι := ι) K hb (show 0 < max C 1 from
    zero_lt_one.trans_le (le_max_right _ _))
  refine ⟨k,fun z n hn => hk n hn z _ inferInstance _ ?_⟩
  intro u v
  refine ⟨_,fun a => ?_,diff_form K y z rfl n u v⟩
  exact (diff_height K y (indicator K a) (fun i j => hM ⟨(a,i,j),rfl⟩) n u v).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))

end Scales
end
end Astra.Square
#print axioms Astra.Square.Scales.block_delays
