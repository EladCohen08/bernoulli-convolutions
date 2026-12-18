import Renyi.DMix

/-! # One-step contraction on the tree of low residues -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

structure Tree (f : ℕ → ℤ → ℝ) (A η C : ℝ) (L : ℕ) : Prop where
  nn : ∀ j z, 0 ≤ f j z
  period : ∀ j z, f j (low j z) = f j z
  cap : ∀ j z, f j z ≤ C * exp (A*j)
  extend : ∀ j k z, f (j+k) z ≤ C * exp (A*k) * f j z
  step : ∀ j z, f (j+L) z ≤ exp (A*L) * f j z
  avg : ∀ j z, (2 / 2^L) * ∑ i ∈ bits L, f (j+L) (join j z i) ≤ exp (-η*L) * f j z

variable {f : ℕ → ℤ → ℝ} {A η C τ K : ℝ} {L : ℕ}
  {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (P : Law Ω) (X : Ω → ℤ)

def mixed (τ K : ℝ) (j : ℕ) (x : ι → Ω) := flag (K ≤ turns P X τ j x)

omit [DecidableEq ι] in
lemma mixed_reads {j n : ℕ} (h : j ≤ n) :
    Reads (seenAt ι X n) (mixed P X τ K j) := by
  intro x y e
  have he : turns P X τ j x = turns P X τ j y :=
    sum_congr rfl fun i _ => live_reads P X τ j _ _ (low_of h (congrFun e i))
  rw [mixed,mixed,he]

omit [Fintype Ω] [DecidableEq ι] in
lemma sum_reads (j : ℕ) (r : ℤ) {x y : ι → Ω} (e : seenAt ι X j y = seenAt ι X j x) :
    low j (shifted X r y) = low j (shifted X r x) :=
  low_add (r := ∑ i, X (y i)) (s := ∑ i, X (x i)) rfl
    (Int.ModEq.sum fun i _ => congrFun e i)

lemma Tree.eq_of (h : Tree f A η C L) {n : ℕ} {x y : ℤ} (he : low n x = low n y) :
    f n x = f n y := by rw [← h.period n x,he,h.period]

omit [Fintype Ω] [DecidableEq ι] in
lemma split_after (j : ℕ) (r : ℤ) (x : ι → Ω) :
    shifted X r x = join j (r + ∑ i, prefixAt X j (x i)) (after X j x) := by
  rw [shifted,join,after,mul_sum,add_assoc,← sum_add_distrib]
  exact congrArg (r+·) (sum_congr rfl fun i _ => (split_int j (X (x i))).symm)

omit [Fintype Ω] [DecidableEq ι] in
lemma Tree.shift_read (h : Tree f A η C L) (n : ℕ) (r : ℤ) :
    Reads (seenAt ι X n) (fun x => f n (shifted X r x)) :=
  fun _ _ e => h.eq_of (sum_reads X n r e)

lemma Tree.mix_step (h : Tree f A η C L) (hp : P.Full) (j : ℕ) (r : ℤ) (x : ι → Ω)
    (hm : ∀ i : ℤ, ((P.iid ι).given (seenAt ι X j) x).pr
        (fun y => low L (after X j y) = low L i) ≤ 2 / 2^L) :
    ((P.iid ι).given (seenAt ι X j) x).E (fun y => f (j+L) (shifted X r y)) ≤
      exp (-η*L) * f j (shifted X r x) := by
  let z := r + ∑ i, prefixAt X j (x i)
  let Q := (P.iid ι).given (seenAt ι X j) x
  have hh : f j z = f j (shifted X r x) := by
    refine h.eq_of ?_
    rw [split_after X j,low_iff,join]
    change 2^j ∣ z + 2^j * after X j x - z
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..
  rw [← hh]
  refine le_trans (b := Q.E (fun y => ∑ i ∈ bits L, flag (low L (after X j y) = low L i) *
      f (j+L) (join j z i))) ?_ (le_trans ?_ (h.avg j z))
  · apply (P.iid ι).given_mono (P.iid_full hp)
    intro y he
    let i := low L (after X j y)
    refine le_trans ?_ (single_le_sum (f := fun k => flag (low L (after X j y) = low L k) *
      f (j+L) (join j z k)) (fun _ _ => mul_nonneg (flag_nonneg _) (h.nn ..)) (low_mem L (after X j y)))
    rw [low_low le_rfl,flag_true rfl,one_mul]
    apply le_of_eq
    apply h.eq_of
    rw [split_after X j r y,show (∑ k, prefixAt X j (y k)) = ∑ k, prefixAt X j (x k) from
      sum_congr rfl fun k _ => congrFun he k,low_iff,join,join,pow_add]
    change 2^j*2^L ∣ z + 2^j*i - (z + 2^j*after X j y)
    rw [add_sub_add_left_eq_sub,← mul_sub]
    exact mul_dvd_mul_left _ (low_iff.mp (low_low le_rfl _).symm)
  rw [Q.sumE,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [Q.mul']
    exact mul_le_mul_of_nonneg_right (hm i) (h.nn ..)

end
end Astra.Dyad
