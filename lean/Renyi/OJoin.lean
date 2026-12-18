import Renyi.OLoss

/-! # Equality of the laws in the block and the original coordinates -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet Word)
noncomputable section
variable {Ω α : Type} [Fintype Ω] [Fintype α] (A : Alphabet α)

lemma series_step (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (m : ℕ) (f : ℝ → ℝ) :
    (P.iid (Fin (m+1))).E (fun x => f (series B X (m+1) x)) =
    (P.iid (Fin m)).E (fun x => P.E fun y => f (series B X m x+B⁻¹^m*X y)) := by
  have hh (x : Fin m → Ω) : P.E (fun y => f (series B X m x+B⁻¹^m*X y)) =
      (P.iid (Fin 1)).E (fun y => f (series B X m x+B⁻¹^m*X (y 0))) :=
    (P.marginal (0:Fin 1) (fun y => f (series B X m x+B⁻¹^m*X y))).symm
  simp_rw [hh]
  unfold Law.E
  rw [← (Fin.appendEquiv (α := Ω) m 1).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,Law.iid_w,series,Fin.sum_univ_add,
    Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,
    Fin.sum_univ_one,Fin.val_zero,Nat.add_zero,mul_sum,mul_assoc]

lemma word_chunks (β : ℝ) (n m : ℕ) (f : ℝ → ℝ) :
    (wordLaw A (n*m)).E (fun w => f (block A β (n*m) w)) =
    ((wordLaw A n).iid (Fin m)).E (fun w => f (series (β^n) (block A β n) m w)) := by
  induction m generalizing f with
  | zero => simp [series,block,Many.val]
  | succ m ih =>
    rw [series_step,← ih (fun z => (wordLaw A n).E fun y => f (z+(β^n)⁻¹^m*block A β n y))]
    rw [Nat.mul_succ,append_E]
    apply Law.cong
    intro x
    apply Law.cong
    intro y
    simp only [block,Many.append_value,inv_pow,pow_mul]
    congr 1
    ring

lemma chunks_energy {q : ℝ} (hq : 1 < q) (β : ℝ) (n m : ℕ) :
    coarse A β q (n*m) =
      en ((wordLaw A n).iid (Fin m)) (slot (β^n) (block A β n) m) q := by
  let c := bin A β (n*m)
  let d := slot (β^n) (block A β n) m (N := m)
  let P := wordLaw A (n*m)
  let Q := (wordLaw A n).iid (Fin m)
  have he (f : ℤ → ℝ) : P.E (fun x => f (c x)) = Q.E (fun y => f (d y)) := by
    have hx := word_chunks A β n m (fun z => f ⌊β^(n*m)*z⌋)
    simp only [P,Q,c,d,bin,tip,slot,front_done]
    rw [pow_mul β] at hx
    simpa only [pow_mul β] using hx
  have hh (x) : P.cell c x = hist Q d (c x) := by
    rw [P.cell_eq]
    exact he (fun v => flag (v = c x))
  change en P c q = en Q d q
  rw [en_cell _ _ hq,en_cell _ _ hq]
  simp_rw [hh]
  exact (he (fun v => hist Q d v ^ (q-1))).trans (Q.cong fun x => by rw [hist_eq])

lemma block_series (β : ℝ) (n : ℕ) :
    series β (fun i => amp β * A.d i) n = block A β n := by
  ext x
  simp only [series,block,Many.val,Many.term,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma block_energy {β : ℝ} (hb : 1 < β) {q : ℝ} (hq : 1 < q) (n : ℕ) :
    en (wordLaw A n) (block A β n) q = Renyi.Z A β⁻¹ q n := by
  have h (c : Word α n → ℝ) (P : Law (Word α n)) (hq : 1 < q) :
      en P (fun x => amp β * c x) q = en P c q := by
    apply le_antisymm
    · apply en_refine P _ hq
      exact fun x y h => mul_left_cancel₀ (amp_pos hb).ne' h
    apply en_refine P _ hq
    exact fun x y h => congrArg _ h
  rw [← exact_en]
  exact h _ _ hq

end
end Astra.Orders
