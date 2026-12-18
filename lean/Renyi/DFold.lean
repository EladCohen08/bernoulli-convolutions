import Renyi.DPermute

/-! # Folding an integer convolution onto a cyclic group -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {f : ℕ → ℤ → ℝ} {q u δ : ℝ} {n : ℕ}
    {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ)

def folds := Icc (-1:ℤ) 1

lemma folded (hf : ∀ j i, 0 ≤ f j i) (ht : ∀ j i, f j (low j i) = f j i)
    (hx : ∀ x, |(X x:ℝ)| ≤ 2^n/2) {i : ℤ} (hi : i ∈ bits n) :
    blur P X (f n) i ≤ ∑ j ∈ folds, blur P X (slice f n) (i+2^n*j) := by
  unfold blur
  rw [← P.sumE]
  apply P.mono
  intro x
  let k := tail n (i-X x)
  have hm : -k ∈ folds := by
    have hx' : -(2:ℤ)^n ≤ X x ∧ X x ≤ 2^n := by
      have hy := abs_le.mp (hx x)
      have h0 : (0:ℝ) ≤ 2^n := by positivity
      exact_mod_cast (show -(2:ℝ)^n ≤ X x ∧ (X x:ℝ) ≤ 2^n by constructor <;> linarith)
    have hr := mem_Ico.mp (low_mem n (i-X x))
    have hh : low n (i-X x) + 2^n*k = i-X x := split_int _ _
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    have h0 : (0:ℤ) < 2^n := by positivity
    rw [folds,mem_Icc]
    constructor <;> nlinarith
  refine le_trans ?_ (single_le_sum (f := fun j => slice f n (i+2^n*j-X x))
    (fun j _ => slice_nn hf _ _) hm)
  have he : i + 2^n*(-k) - X x = low n (i-X x) := by
    have hh : low n (i-X x) + 2^n*k = i-X x := split_int _ _
    linarith
  rw [he,slice,ite_eq_left (low_mem ..),ht]

lemma fold_budget (hf : ∀ j i, 0 ≤ f j i) (ht : ∀ j i, f j (low j i) = f j i)
    (hq : 1 < q) (hs : Strong f q δ u n) (hp : P.Full)
    (hx : ∀ x, |(X x:ℝ)| ≤ 2^n/2) (ha : ∀ v, hist P X v ≤ exp (-δ*n)) :
    ∑ i ∈ bits n, blur P X (f n) i ^ q ≤
      (3:ℝ)^q * (powerSum f q n * exp (-u*n)) := by
  let F := blur P X (slice f n)
  have hK (j : ℤ) (_ : j ∈ folds) :
      Budget q (fun i => F (i+2^n*j)) (powerSum f q n*exp (-u*n)) :=
    (hs P X hp hx ha).reindex (c := fun i => i+2^n*j) (fun _ _ h => add_right_cancel h)
  have hm := blend hq.le (fun _ (_ : _ ∈ folds) => zero_le_one)
    (fun _ _ _ => P.nonneg fun _ => slice_nn hf ..) hK (bits n)
  have hc : folds.card = 3 := by rw [folds,Int.card_Icc]; norm_num
  simp only [one_mul,sum_const,hc,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at hm
  exact le_trans (sum_le_sum (fun i hi => rpow_le_rpow (P.nonneg fun _ => hf ..)
    (folded P X hf ht hx hi) (by linarith : 0 ≤ q))) hm

end
end Astra.Dyad
