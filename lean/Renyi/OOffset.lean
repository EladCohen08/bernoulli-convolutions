import Renyi.OSkip

/-! # Choosing a common progression of energetic scales for all copies -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] {R θ t : ℝ}
    {Y : Ω → ℝ} {c : ℕ → Ω → ℤ} {l k : ℕ}
variable (P : Law Ω)

def raised (R t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (l k o : ℕ) (x : ι → Ω) :=
  accumulated P (R^l) t (stretch R Y (o+l)) (stride c (o+l) l) k x

lemma single_gain (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (hl : 0 < l)
    (hk : 4 ≤ θ*k) (ht : 0 ≤ θ) (x : Ω)
    (hx : 2*θ*(↑(l*(k+1)):ℝ) ≤ drift P R Y c (l*(k+1)) x) :
    l*(θ*k) ≤ ∑ o ∈ range l, drift P (R^l) (stretch R Y (o+l)) (stride c (o+l) l) k x := by
  have h1 : drift P R Y c (l*(k+1)) x =
      drift P R Y c l x + ∑ o ∈ range l, ∑ j ∈ range k, P.vari R Y c (o+l+l*j) x := by
    unfold drift
    rw [Nat.mul_succ,add_comm (l*k),sum_range_add,sum_stride]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun o _ => sum_congr rfl fun j _ => by rw [show l+(o+l*j) = o+l+l*j by omega]
  rw [h1] at hx
  push_cast at hx
  have h2 := drift_le P hp hr hc l x
  apply le_trans _ (sum_le_sum (s := range l) fun o _ => sum_le_sum (s := range k) fun j _ =>
    subvariance P hp (by linarith : 0 < R) hc hl (o+l) j x)
  linarith only [h2,hx,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg l),
    mul_nonneg (Nat.cast_nonneg l) ht]

lemma find_offset (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (hl : 0 < l)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 0 < t) (hk : 4 ≤ θ*k) (ht' : 0 ≤ θ)
    (x : ι → Ω) (hx : ∀ i, 2*θ*(↑(l*(k+1)):ℝ) ≤ drift P R Y c (l*(k+1)) (x i)) :
    ∃ o ∈ range l, θ*k ≤ raised P R t Y c l k o x := by
  have hu := sum_le_sum (s := univ) fun i _ => single_gain P hp hr hc hl hk ht' _ (hx i)
  rw [sum_const,card_univ,nsmul_eq_mul,hm,sum_comm] at hu
  have he (o) : raised P R t Y c l k o x =
      (∑ i, drift P (R^l) (stretch R Y (o+l)) (stride c (o+l) l) k (x i)) / t^2 := by
    unfold raised accumulated spread drift
    rw [← sum_div,sum_comm]
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne') hn
  simp_rw [he] at hh
  rw [← sum_div,sum_const,card_range,nsmul_eq_mul,div_lt_iff₀ (by positivity)] at hh
  linarith

lemma offset_pay (hp : P.Full) (hr : 1 < R) (hc : Tiles R Y c) (hl : 0 < l)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 0 < t) (hk : 4 ≤ θ*k) (ht' : 0 ≤ θ)
    (x : ι → Ω) :
    1 ≤ (∑ i, flag (drift P R Y c (l*(k+1)) (x i) < 2*θ*(↑(l*(k+1)):ℝ))) +
      ∑ o ∈ range l, flag (θ*k ≤ raised P R t Y c l k o x) := by
  by_cases hx : ∀ i, 2*θ*(↑(l*(k+1)):ℝ) ≤ drift P R Y c (l*(k+1)) (x i)
  · obtain ⟨o,ho,he⟩ := find_offset P hp hr hc hl hm ht hk ht' x hx
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => flag_nonneg _) ?_
    refine le_trans ?_ (single_le_sum (f := fun p => flag (θ*k ≤ raised P R t Y c l k p x))
      (fun _ _ => flag_nonneg _) ho)
    exact (flag_true he).symm.le
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => flag_nonneg _)
  refine le_trans ?_ (single_le_sum (f := fun j =>
    flag (drift P R Y c (l*(k+1)) (x j) < 2*θ*(↑(l*(k+1)):ℝ)))
    (fun _ _ => flag_nonneg _) (mem_univ i))
  exact (flag_true hi).symm.le

end
end Astra.Orders
