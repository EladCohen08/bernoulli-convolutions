import Renyi.WLocal

/-! # Remove the finitely many zeros of a tail product -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open Polynomial
variable {α : Type} [Fintype α] {A : Alphabet α} {β C ε : ℝ} {Q : ℕ} {F : ℤ[X]}
  (hβ : Fourier.AlgBase β F) (hq : Period β Q) (hc : 0 < C)
  (hw : Windows β (spec A β Q) C)
include hβ hq hc hw

lemma avoid_many {s : Set ℝ} (hs : s.Finite) (hx : ∀ x ∈ s, 1 ≤ |x|) (he : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ s ⊆ U ∧ SmallOn A β Q U ε := by
  induction s, hs using Set.Finite.induction_on generalizing ε with
  | empty =>
    refine ⟨∅,isOpen_empty,Set.Subset.rfl,Eventually.of_forall fun n t ht => ?_⟩
    have h : t = ∅ := eq_empty_of_forall_notMem fun i hi => ht i hi
    rw [h,sum_empty];exact he.le
  | @insert x s h hs ih =>
    obtain ⟨U,hu,h1,h2⟩ := avoid hβ hq.pos hc hw (hx x (Set.mem_insert x s)) (half_pos he)
    obtain ⟨V,hv,h3,h4⟩ := ih (fun y hy => hx y (Set.mem_insert_of_mem _ hy)) (half_pos he)
    refine ⟨U ∪ V,hu.union hv,Set.insert_subset (Or.inl h1)
      (h3.trans Set.subset_union_right),?_⟩
    simpa only [add_halves] using h2.union h4

lemma omit_zeros (R : ℝ) (m : ℕ) :
    ∃ (U : Set ℝ) (δ : ℝ), 0 < δ ∧ SmallOn A β Q U 1 ∧
      ∀ x : ℝ, |x| ≤ R → x ∉ U → δ ≤ spec A β Q m x := by
  have hx (x) (hx : x ∈ {x ∈ Set.Icc (-R) R | spec A β Q m x = 0}) : 1 ≤ |x| := by
    by_contra! ht
    have hl := spec_small A hβ.one_lt hq m ht.le
    rw [hx.2] at hl
    norm_num at hl
  obtain ⟨U,ho,hu,hs⟩ := avoid_many hβ hq hc hw (zeros A β Q m R) hx one_pos
  let E := Set.Icc (-R) R ∩ Uᶜ
  by_cases he : E.Nonempty
  · obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.inter_right ho.isClosed_compl).exists_isMinOn he
      (spec_cont A β Q m).continuousOn
    have hn : 0 < spec A β Q m x :=
      (spec_nn ..).lt_of_ne (fun he' => hx.2 (hu ⟨hx.1,he'.symm⟩))
    exact ⟨U,_,hn,hs,fun t ht hn => hmin ⟨abs_le.mp ht,hn⟩⟩
  exact ⟨U,1,one_pos,hs,fun t ht hn => (he ⟨t,abs_le.mp ht,hn⟩).elim⟩

end
end Astra.Spacing
