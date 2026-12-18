import Renyi.DBits

/-! # The cost of revealing a binary digit -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ)

def prefixAt (j : ℕ) (x : Ω) := low j (X x)
def digitAt (j : ℕ) (x : Ω) := low 1 (tail j (X x))
def localLaw (j : ℕ) (x : Ω) := P.given (prefixAt X j) x

omit [Fintype Ω] in
lemma prefix_reads {j k : ℕ} (h : j ≤ k) : Reads (prefixAt X k) (prefixAt X j) :=
  fun _ _ e => low_of h e

omit [Fintype Ω] in
lemma digit_two (j : ℕ) (x : Ω) : digitAt X j x = 0 ∨ digitAt X j x = 1 := by
  have hx := mem_Ico.mp (low_mem 1 (tail j (X x)))
  unfold digitAt
  omega

lemma bit_sum (j : ℕ) (f : ℤ → ℝ) :
    P.E (fun x => f (digitAt X j x)) =
      hist P (digitAt X j) 0 * f 0 + hist P (digitAt X j) 1 * f 1 := by
  simp only [hist,Law.pr,← P.mul',← P.add]
  apply P.cong
  intro x
  rcases digit_two X j x with h|h <;> simp [h]

lemma bit_total (j : ℕ) :
    hist P (digitAt X j) 0 + hist P (digitAt X j) 1 = 1 := by
  simpa only [Law.const,mul_one] using (bit_sum P X j (fun _ => 1)).symm

def live (τ : ℝ) (j : ℕ) (x : Ω) :=
  flag (τ ≤ hist (localLaw P X j x) (digitAt X j) 0 ∧
        τ ≤ hist (localLaw P X j x) (digitAt X j) 1)

lemma live_reads (τ : ℝ) (j : ℕ) : Reads (prefixAt X j) (live P X τ j) := by
  intro x y e
  simp only [live,localLaw,P.given_congr e]

lemma transition (hp : P.Full) (j : ℕ) {x y : Ω} (hy : prefixAt X j y = prefixAt X j x) :
    hist (localLaw P X j x) (digitAt X j) (digitAt X j y) =
      P.chance (prefixAt X j) (prefixAt X (j+1)) y := by
  rw [← P.cell_given hp (prefix_reads X (Nat.le_succ j)) hy,Law.cell_eq]
  apply P.given_cong hp
  intro z hz
  exact congrArg flag (propext (low_step (m := 1) (x := X z) (y := X y) (n := j)
    (hz.trans hy.symm)).symm)

lemma branch_bound {p q τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1) :
    exp (-flag (τ ≤ p ∧ τ ≤ q)) * (√p + √q) ≤ 1 + √τ := by
  have hu : √p ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hv : √q ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  by_cases e : τ ≤ p ∧ τ ≤ q
  · rw [flag_true e,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    have ht := sqrt_nonneg τ
    nlinarith [add_one_le_exp (1:ℝ)]
  rw [flag_false e,neg_zero,exp_zero,one_mul]
  by_cases b : τ ≤ p
  · exact add_le_add hu (sqrt_le_sqrt (le_of_not_ge fun a => e ⟨b,a⟩))
  linarith [sqrt_le_sqrt (le_of_not_ge b)]

lemma moment_bit (hp : P.Full) (τ : ℝ) (j : ℕ) (x : Ω) :
    exp (-live P X τ j x) * (localLaw P X j x).E
      (fun y => (√(P.chance (prefixAt X j) (prefixAt X (j+1)) y))⁻¹) ≤ 1 + √τ := by
  let Q := localLaw P X j x
  let p := hist Q (digitAt X j)
  have he : Q.E (fun y => (√(P.chance (prefixAt X j) (prefixAt X (j+1)) y))⁻¹) =
      Q.E (fun y => (√(p (digitAt X j y)))⁻¹) := by
    apply P.given_cong hp
    intro y hy
    rw [show p _ = _ from transition P X hp j hy]
  have ht (i : ℤ) : hist Q (digitAt X j) i * (√(p i))⁻¹ = √(p i) := by
    have hi : 0 ≤ p i := hist_nn ..
    change p i * _ = _
    rcases hi.eq_or_lt with h|h
    · simp [← h]
    rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos_of_pos h).ne',mul_self_sqrt hi]
  rw [he,bit_sum Q X j (fun i => (√(p i))⁻¹),ht,ht]
  exact branch_bound (hist_nn ..) (hist_nn ..) (bit_total Q X j)

end
end Astra.Dyad
