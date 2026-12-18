import Renyi.MFCrowd

/-! # Packing many outputs with controlled cost using only a first moment -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (X f : Ω → ℝ)

def localMass (r y : ℝ) := P.pr (fun x => |y-X x| ≤ r)

lemma finite_net (s : Set ℝ) (h : s ⊆ Set.range X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ s ∧ Separated S r ∧
      ∀ x ∈ s, ∃ y ∈ S, x ∈ closedBall y r := by
  have hu : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ s → Separated S r →
      (S.card:ℝ) ≤ ((univ.image X).card:ℝ) := by
    intro S hS _
    have he : S ⊆ univ.image X := by
      intro x hx
      obtain ⟨z,rfl⟩ := h (hS hx)
      exact mem_image_of_mem X (mem_univ _)
    exact_mod_cast card_le_card he
  obtain ⟨S,hs,hS,_,he⟩ := packing hr hu
  exact ⟨S,hs,hS,he⟩

lemma select_outputs {r u δ U : ℝ} (hr : 0 ≤ r) (hU : 0 < U)
    (hf : ∀ x, 0 ≤ f x) (hmean : P.E f / U ≤ 1-2*δ)
    (hc : P.pr (fun x => u ≤ localMass P X r (X x)) ≤ δ) :
    ∃ S : Finset ℝ, Separated S r ∧ δ ≤ (S.card:ℝ)*u ∧
      ∀ y ∈ S, ∃ x : Ω, X x = y ∧ f x ≤ U := by
  let G := {y | (∃ x : Ω, X x = y ∧ f x ≤ U) ∧ localMass P X r y < u}
  have hg : G ⊆ Set.range X := by
    rintro y ⟨⟨x,hx,_⟩,_⟩
    exact ⟨x,hx⟩
  obtain ⟨S,hs,hS,he⟩ := finite_net X G hg hr
  refine ⟨S,hS,?_,fun y hy => (hs hy).1⟩
  have hh (x : Ω) : 1 ≤ f x/U + flag (u ≤ localMass P X r (X x)) +
      ∑ y ∈ S, flag (|y-X x| ≤ r) := by
    have h0 := div_nonneg (hf x) hU.le
    have h1 := flag_nonneg (u ≤ localMass P X r (X x))
    have h2 : 0 ≤ ∑ y ∈ S, flag (|y-X x| ≤ r) := sum_nonneg fun _ _ => flag_nonneg _
    rcases le_or_gt (f x) U with h | h
    · rcases le_or_gt u (localMass P X r (X x)) with h' | h'
      · rw [flag_true h']; linarith
      obtain ⟨y,hy,hy'⟩ := he (X x) ⟨⟨x,rfl,h⟩,h'⟩
      have hz := single_le_sum (f := fun y => flag (|y-X x| ≤ r))
        (fun _ _ => flag_nonneg _) hy
      rw [mem_closedBall,dist_comm,Real.dist_eq] at hy'
      rw [flag_true hy'] at hz
      linarith
    linarith [(one_lt_div hU).mpr h]
  have ht := P.mono (f := fun _ => 1) hh
  rw [Law.const,Law.add,Law.add,Law.div,Law.sumE] at ht
  have hsum := sum_le_card_nsmul S (localMass P X r) u (fun _ hy => (hs hy).2.le)
  rw [nsmul_eq_mul] at hsum
  change 1 ≤ P.E f / U + P.pr (fun x => u ≤ localMass P X r (X x)) +
    ∑ y ∈ S, localMass P X r y at ht
  linarith

end
end Astra.Multifractal
