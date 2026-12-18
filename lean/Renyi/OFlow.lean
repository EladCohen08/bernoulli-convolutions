import Renyi.OMotion

/-! # A transition inequality stable under mixtures -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {B t r D : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

structure Flow (B r : ℝ) (W : ℕ → ℤ → ℝ) : Prop where
  nn : ∀ j u, 0 ≤ W j u
  initial : ∀ s : Finset ℤ, ∑ u ∈ s, W 0 u ≤ 16 * wire
  step : ∀ (j : ℕ) (u : ℤ) (s : Finset ℤ), (∀ v ∈ s, |(u:ℝ) - v/B| ≤ 2) →
    ∑ v ∈ s, W (j+1) v ≤ fare B r s.card * W j u

lemma Flow.average (P : Law Ω) {W : Ω → ℕ → ℤ → ℝ} (h : ∀ x, Flow B r (W x)) :
    Flow B r (fun j u => P.E (fun x => W x j u)) := by
  refine ⟨fun j u => P.nonneg fun x => (h x).nn j u,fun s => ?_,fun j u s hs => ?_⟩
  · rw [← P.sumE]
    exact P.le fun x => (h x).initial s
  rw [← P.sumE,← P.mul]
  exact P.mono fun x => (h x).step j u s hs

theorem beam_flow (P : Law Ω) (hp : P.Full) (hb : 1 ≤ B) (ht : 2*B ≤ t)
    (hm : (Fintype.card ι:ℝ) = t^2) (hc : Tiles B Y c)
    (hd : 1/4 ≤ D) (hu : D ≤ 1/2) (hr : 0 ≤ r) (z : ℝ) :
    Flow B r (beam P ι B t z D r Y c) := by
  refine ⟨fun _ _ => Law.nonneg _ fun _ =>
    mul_nonneg (exp_pos _).le (pot_pos one_pos _).le,fun u => ?_,fun j u s h => ?_⟩
  · unfold beam
    rw [← Law.sumE]
    apply Law.le
    intro x
    simp only [accumulated,range_zero,sum_empty,mul_zero,exp_zero,one_mul,lens]
    exact lattice_pot hd _ _
  let Q := P.iid ι
  let F := fun x : ι → Ω => exp (r*accumulated P B t Y c j x)
  let G := fun x : ι → Ω => exp (r*spread P B t Y c j x)
  let H := fun x : ι → Ω => ∑ v ∈ s, lens P B t z D Y c (j+1) v x
  have he : ∑ v ∈ s, beam P ι B t z D r Y c (j+1) v =
      Q.E (fun x => F x * G x * H x) := by
    unfold beam
    rw [← Law.sumE]
    apply Law.cong
    intro x
    simp only [accumulated,sum_range_succ,mul_add,exp_add,F,G,H,← mul_sum]
  have hr' : Reads (observe ι c j) (fun x => F x * G x) := by
    intro x y e
    dsimp only [F,G]
    rw [accumulated_read P (t := t) hc j x y e,spread_read P B t Y c j x y e]
  rw [he,← Q.tower_mul (P.iid_full hp) hr',beam,← Law.mul]
  apply Q.mono
  intro x
  change F x * G x * _ ≤ fare B r s.card * (F x * _)
  rw [mul_assoc,mul_left_comm (fare ..)]
  exact mul_le_mul_of_nonneg_left (beam_step P hp hb ht hm hc hd hu hr h z j x) (exp_pos _).le

end
end Astra.Orders
