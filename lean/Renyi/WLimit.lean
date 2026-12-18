import Renyi.WUpper

/-! # Tightness of the sums inside the natural frequency interval -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β C : ℝ} {Q : ℕ}

def bottom (A : Alphabet α) (β : ℝ) (Q : ℕ) (j : ℤ) := ⨅ n, spec A β Q n j

lemma bottom_le (A : Alphabet α) (β : ℝ) (Q n : ℕ) (j : ℤ) :
    bottom A β Q j ≤ spec A β Q n j :=
  ciInf_le (f := fun m => spec A β Q m j)
    ⟨0, by rintro _ ⟨m,rfl⟩; exact spec_nn ..⟩ n

lemma bottom_bound (hw : Windows β (spec A β Q) C) (hb : 1 < β) (s : Finset ℤ) :
    ∑ j ∈ s, bottom A β Q j ≤ C := by
  obtain ⟨B,hB⟩ := (s.finite_toSet.image (fun j : ℤ => |(j:ℝ)|)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B hb
  refine (sum_le_sum fun j _ => bottom_le A β Q n j).trans (hw n 0 s ?_)
  intro j hj
  rw [sub_zero]
  exact (hB ⟨j,hj,rfl⟩).trans hn.le

lemma inside (hb : 1 < β) (hq : Period β Q) {n : ℕ} {j : ℤ} (hj : |(j:ℝ)| ≤ β^n) :
    spec A β Q n j ≤ 2 * bottom A β Q j := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  refine le_ciInf fun m => ?_
  refine le_trans ?_ (spec_anti A β Q j (Nat.le_add_left m n))
  change _ ≤ spec A β Q (n+m) j
  rw [spec_join,div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (spec_small A hb hq m ?_) (spec_nn ..)
  rw [abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^n),inv_pow,inv_mul_le_iff₀
    (by positivity),mul_one]
  exact hj

lemma tight (A : Alphabet α) (hw : Windows β (spec A β Q) C)
    (hb : 1 < β) (hq : Period β Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ n : ℕ, ∀ s : Finset ℤ,
      (∀ i ∈ s, B < |(i:ℝ)| ∧ |(i:ℝ)| ≤ β^n) →
      ∑ i ∈ s, spec A β Q n i ≤ ε := by
  let f (s : Finset ℤ) := ∑ i ∈ s, bottom A β Q i
  have hd : BddAbove (Set.range f) :=
    ⟨C,by rintro _ ⟨s,rfl⟩;exact bottom_bound hw hb s⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) (half_pos he))
  obtain ⟨B,hB⟩ := (u.finite_toSet.image (fun j : ℤ => |(j:ℝ)|)).bddAbove
  filter_upwards [eventually_ge_atTop B] with b hb' n s hs
  have hdis : Disjoint u s := disjoint_left.mpr fun i hi hi' =>
    (hs i hi').1.not_ge ((hB ⟨i,hi,rfl⟩).trans hb')
  have hx := le_csSup hd (Set.mem_range_self (f := f) (u ∪ s))
  have heq : f (u ∪ s) = f u + f s := sum_union hdis
  rw [heq] at hx
  refine (sum_le_sum fun i hi => inside (A := A) hb hq (hs i hi).2).trans ?_
  rw [← mul_sum]
  change 2*f s ≤ ε
  linarith

end
end Astra.Spacing
