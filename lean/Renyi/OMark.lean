import Renyi.OCloud

/-! # Allocating each block to a valid delay

A block with no diffuse later release has a large exact atom relative
to its initial label. This alternative is measured in energy, without a
uniform bound on individual atoms.
-/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω I : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℝ}
    {q B r C : ℝ} {J : Finset ℕ} {K : ℕ}

def marked (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r : ℝ) (K d : ℕ) (x : Ω) :=
  if d = 0 then r^K * P.cell (label B X 0) x ≤ P.cell X x else release P B X J r d x

lemma coverage (hp : P.Full) (hJ : Delays B X J) (hb : 1 < B)
    (hx : ∀ x, |X x| ≤ 1/512) (hr : 0 < r) (hu : r ≤ 1) (hk : J.card ≤ K) (x : Ω) :
    ∃ d ∈ J, marked P B X J r K d x := by
  by_contra! hh
  have hd (d : ℕ) (h : d ∈ J.erase 0) :
      r ≤ P.chance (seen B X J d) (seen B X J (d+1)) x := by
    have hn := hh d (mem_erase.mp h).2
    rw [marked,ite_eq_right (mem_erase.mp h).1,release,Delay.threshold,
      ite_eq_right (mem_erase.mp h).1,mul_one] at hn
    exact (lt_of_not_ge hn).le
  have h0 := hh 0 hJ.zero
  rw [marked,ite_eq_left rfl] at h0
  apply h0
  apply le_trans _ (eventual_reveal P hp hJ hb hx x)
  rw [← mul_prod_erase J _ hJ.zero,mul_comm (r^K)]
  have ha : P.cell (label B X 0) x ≤ P.chance (seen B X J 0) (seen B X J 1) x := by
    rw [Law.chance,initial_cell,div_one]
    exact P.cell_mono (fun y z e => seen_step (seen_zero y z) (fun _ => e)) x
  refine mul_le_mul ha ?_ (pow_nonneg hr.le _) (P.chance_pos hp _ _ _).le
  refine (pow_le_pow_of_le_one hr.le hu (show (J.erase 0).card ≤ K from (card_le_card (erase_subset ..)).trans hk)).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => hr.le) hd

lemma marked_energy (P : Law Ω) (hq : 1 < q) (hc : 0 < C)
    (Y : Ω → I) (Z : Ω → ℤ) (F : Ω → Prop)
    (h : ∀ x, F x → P.cell Z x ≤ C * P.cell Y x) :
    Budget q (batch P Z (fun x => flag (F x))) (C^(q-1) * en P Y q) := by
  let f := fun x => flag (F x)
  let u := batch P Z f
  have hf (x) : 0 ≤ f x := flag_nonneg _
  have hu (i) : 0 ≤ u i := batch_nn _ _ hf _
  have he (x) : u (Z x) ≤ P.cell Z x := by
    rw [Law.cell_eq]
    exact P.mono fun y => mul_le_of_le_one_left (flag_nonneg _) (flag_one _)
  let g := fun x => f x*u (Z x)^(q-1)
  have hg (x) : 0 ≤ g x := mul_nonneg (hf x) (rpow_nonneg (hu _) _)
  have ht (i) : batch P Z g i = u i ^ q := by
    rw [power_step (hu i) hq]
    change _ = P.E _ * _
    rw [← P.mul']
    apply P.cong
    intro x
    unfold g
    by_cases hh : Z x = i
    · rw [hh,flag_true rfl,mul_one,mul_one]
    rw [flag_false hh,mul_zero,mul_zero,zero_mul]
  intro s
  change ∑ i ∈ s, u i ^ q ≤ _
  simp_rw [← ht]
  refine (batch_sum P Z hg s).trans ?_
  rw [en_cell P Y hq,← P.mul]
  apply P.mono
  intro x
  have hn := hist_nn P Y (Y x)
  rw [hist_eq] at hn
  rw [← mul_rpow hc.le hn]
  by_cases hx : F x
  · unfold g f
    rw [flag_true hx,one_mul]
    exact rpow_le_rpow (hu _) ((he x).trans (h x hx)) (sub_nonneg.mpr hq.le)
  unfold g f
  rw [flag_false hx,zero_mul]
  exact rpow_nonneg (mul_nonneg hc.le hn) _

end
end Astra.Orders
