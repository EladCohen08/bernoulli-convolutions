import Renyi.MFMass

/-! # Finite separated families and energy bounds -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

def Separated (S : Finset ℝ) (r : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y

lemma packing {s : Set ℝ} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ s → Separated S r → (S.card:ℝ) ≤ C) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ s ∧ Separated S r ∧ (S.card:ℝ) ≤ C ∧
      ∀ x ∈ s, ∃ y ∈ S, x ∈ closedBall y r := by
  let T : Set ℕ := {n | ∃ S : Finset ℝ, (S : Set ℝ) ⊆ s ∧ Separated S r ∧ S.card = n}
  have hn : T.Nonempty := ⟨0,∅,by simp,by simp [Separated],rfl⟩
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have hb : BddAbove T := by
    refine ⟨N,?_⟩
    rintro n ⟨S,hs,hS,rfl⟩
    exact_mod_cast (h S hs hS).trans hN.le
  obtain ⟨S,hs,hS,hc⟩ := Nat.sSup_mem hn hb
  refine ⟨S,hs,hS,h S hs hS,?_⟩
  intro x hx
  by_contra! hh
  have hu (y) (hy : y ∈ S) : r < dist x y :=
    lt_of_not_ge fun he => hh y hy (mem_closedBall.mpr he)
  have hnx : x ∉ S := fun he => (hu x he).not_ge (by rwa [dist_self])
  have ht : (insert x S).card ∈ T := by
    refine ⟨insert x S,by simpa only [coe_insert] using Set.insert_subset hx hs,?_,rfl⟩
    intro u hu' v hv hne
    rcases mem_insert.mp hu' with rfl | huS
    · rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (hne rfl)
      exact hu v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [dist_comm]; exact hu u huS
    exact hS u huS v hv hne
  have hd := le_csSup hb ht
  rw [card_insert_of_notMem hnx,hc] at hd
  omega

lemma separated_energy {μ : Measure ℝ} {f : ℝ → ℝ} {a r : ℝ} {S : Finset ℝ}
    (hs : Separated S (2*r)) (hf : Integrable f μ) (hn : ∀ y, 0 ≤ f y)
    (h : ∀ x ∈ S, a ≤ ∫ y in closedBall x r, f y ∂μ) :
    (S.card:ℝ) * a ≤ ∫ y, f y ∂μ := by
  have hd : (S : Set ℝ).Pairwise (Function.onFun Disjoint (fun x => closedBall x r)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hu := hs x hx y hy hxy
    linarith [dist_triangle_left x y z, mem_closedBall.mp hz, mem_closedBall.mp hz']
  have hh := integral_biUnion_finset (μ := μ) (f := f) S (s := fun x => closedBall x r)
    (fun _ _ => measurableSet_closedBall) hd (fun _ _ => hf.integrableOn)
  have hh' := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← hh] at hh'
  exact hh'.trans (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hn) hf)

end
end Astra.Multifractal
