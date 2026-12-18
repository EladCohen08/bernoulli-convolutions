import Renyi.DOffsets

/-! # Many resampled blocks have a nearly uniform sum -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (P : Law Ω) (X : Ω → ℤ)
  {L n : ℕ} {τ K δ : ℝ}

def shortfall (τ δ : ℝ) (n : ℕ) (x : ι → Ω) :=
  ∑ i, flag (usage P X τ n (x i) < δ/8*n)

omit [DecidableEq ι] in
lemma shortfall_nn (x : ι → Ω) : 0 ≤ shortfall P X τ δ n x :=
  sum_nonneg fun _ _ => flag_nonneg _

lemma shortfall_mean (h : Noise P X 2 δ n) (ht : √τ ≤ δ/8) :
    (P.iid ι).E (shortfall P X τ δ n) ≤ (Fintype.card ι:ℝ) * (2 * exp (-(δ/4)*n)) := by
  unfold shortfall
  rw [Law.sumE]
  refine (sum_le_card_nsmul univ _ (2 * exp (-(δ/4)*n)) (fun i _ => ?_)).trans_eq ?_
  · rw [P.marginal i (fun x => flag (usage P X τ n x < δ/8*n))]
    exact low_usage τ h ht
  rw [card_univ,nsmul_eq_mul]

lemma usage_more (τ : ℝ) (n L : ℕ) (x : Ω) : usage P X τ (n+L) x ≤ usage P X τ n x + L := by
  rw [usage,sum_range_add]
  apply add_le_add le_rfl
  exact (sum_le_card_nsmul _ _ _ (fun i _ => flag_one _)).trans_eq (by simp)

omit [DecidableEq ι] in
lemma turns_le (τ K : ℝ) (hk : 0 ≤ K) (n : ℕ) (x : ι → Ω) :
    turns P X τ n x ≤ K + (Fintype.card ι:ℝ) * mixed P X τ K n x := by
  by_cases h : K ≤ turns P X τ n x
  · rw [mixed,flag_true h,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left hk)
    exact (sum_le_card_nsmul _ _ _ (fun i _ => flag_one _)).trans_eq (by simp)
  rw [mixed,flag_false h,mul_zero,add_zero]
  exact le_of_not_ge h

omit [DecidableEq ι] in
lemma many_mixed (hl : 0 < L) (hk : 0 ≤ K) (hm : 0 < (Fintype.card ι:ℝ))
    (hK : K ≤ (Fintype.card ι:ℝ) * (δ/32))
    (hn : (L:ℝ) ≤ δ/32*(↑(n+L):ℝ)) (x : ι → Ω)
    (hx : ∀ i, δ/8*(↑(n+L):ℝ) ≤ usage P X τ (n+L) (x i)) :
    ∃ r ∈ range L, δ/16*(↑(n+L):ℝ) ≤ L*tally L (fun j => mixed P X τ K j x) (n+r) := by
  let m := (Fintype.card ι:ℝ)
  have hv : m*(δ/8*(↑(n+L):ℝ)-L) ≤ ∑ j ∈ range n, turns P X τ j x := by
    unfold turns
    rw [sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul,m,usage] using (sum_le_sum (s := univ) (fun i _ =>
      show δ/8*(↑(n+L):ℝ)-L ≤ usage P X τ n (x i) by linarith [hx i,usage_more P X τ n L (x i)]))
  have hb := hv.trans (sum_le_sum fun j _ => turns_le P X τ K hk j x)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hb
  have hz : δ/16*(↑(n+L):ℝ) ≤ ∑ j ∈ range n, mixed P X τ K j x := by
    apply (mul_le_mul_iff_right₀ hm).mp
    have hn' : (n:ℝ)*K ≤ (↑(n+L):ℝ)*(m*(δ/32)) :=
      mul_le_mul (by exact_mod_cast Nat.le_add_right n L) hK hk (by positivity)
    change m*_ ≤ _ + m*_ at hb
    change m*_ ≤ m*_
    linarith only [hb,hn',mul_le_mul_of_nonneg_left hn (show 0 ≤ m from hm.le)]
  rw [← tally_all hl] at hz
  by_contra! hc
  have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne') hc
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg L))) hh

end
end Astra.Dyad
