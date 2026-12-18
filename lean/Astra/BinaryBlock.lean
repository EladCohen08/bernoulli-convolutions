import Astra.BlockEntropy
import Astra.PairDistance
import Astra.Density.Reduction

/-! # A fair pair inside a block of biased binary digits

An explicit finite version of the first part of §3 of real-windows.tex.
The hypotheses on the endpoints only involve the rate of separation of the
finite sums, the support radius and the entropy of a single bit.
-/
open Finset Real
namespace Astra.Information
noncomputable section

def coin (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Tensor.Law (Fin n) Bool where
  p _ b := if b then p else 1 - p
  nonneg _ b := by split <;> linarith
  total _ := by simp

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ)

theorem coin_entropy : totalEntropy (coin n p hp hp') = n * binEntropy p := by
  simp [totalEntropy, coin, binEntropy, log_inv]
  ring

def digits (lam : ℝ) (i : Fin n) (b : Bool) := lam ^ (i : ℕ) * Density.dig b
def value (lam : ℝ) (x : Fin n → Bool) := ∑ i, digits n lam i (x i)

theorem initial_cover {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (v K : ℕ) (hK : 1 / (1 - lam) < K) (x : Fin n → Bool) :
    realCell (digits n lam) v x ∈ Ico 0 ((2 : ℤ)^v * K) := by
  have hX : 0 ≤ value n lam x := by
    refine sum_nonneg fun i _ => ?_
    unfold digits Density.dig
    split <;> positivity
  have hu : value n lam x ≤ ∑ i ∈ range n, lam ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_le_sum fun i _ => ?_
    unfold digits Density.dig
    split <;> simp [pow_nonneg h0.le]
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h0.le h1
  rw [Nat.Ico_zero_eq_range, pow_zero] at hg
  refine mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) hX), Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_mul_of_pos_left ((hu.trans hg).trans_lt hK) (by positivity)

private def extendBit (x : Fin n → Bool) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false

private theorem extend_eq (lam : ℝ) (x : Fin n → Bool) :
    ∑ i ∈ range n, lam ^ i * Density.dig (extendBit n x i) = value n lam x := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [value, digits, extendBit]

theorem terminal_injective (lam C : ℝ)
    (h : ∀ a b : ℕ → Bool, (∃ i < n, a i ≠ b i) →
      exp (-C * n) ≤ |∑ i ∈ range n, lam^i * Density.dig (a i) -
        ∑ i ∈ range n, lam^i * Density.dig (b i)|)
    (t : ℕ) (ht : C * n ≤ (t:ℝ) * log 2) :
    Function.Injective (realCell (digits n lam) t) := by
  intro x y he
  by_contra hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have hd := h (extendBit n x) (extendBit n y)
    ⟨i, i.isLt, by simpa [extendBit] using hi⟩
  rw [extend_eq, extend_eq] at hd
  refine (same_cell he).not_ge (le_trans ?_ hd)
  rw [neg_mul,exp_neg,one_div,inv_le_inv₀ (by positivity) (exp_pos _),
    ← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  exact ht

theorem binary_block (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (K : ℕ) (hK : 1 / (1 - lam) < K) (t : ℕ → ℕ) (ht : Monotone t)
    (N : ℕ) (hN : 0 < N) (hsep : Function.Injective (realCell (digits n lam) (t N)))
    (u : ℝ) (hu : 0 < u)
    (hsurplus : 3 * u * N + (t 0 * log 2 + log K) ≤ n * binEntropy p) :
    ∃ j < N, ∃ r : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ r x ∧ r x ≤ (coin n p hp hp').wt x) ∧
      Paired (apart (value n lam) (t j) (t (j+1))) ((coin n p hp hp').wt - r) ∧
      ∑ x, r x ≤ 3 * exp (-u) + (2 * n * (2 + log 2)^2 + 64 * N) / (u^2 * N) := by
  let L := coin n p hp hp'
  have hL (i b) : 0 < L.p i b := by simp only [L, coin]; split <;> linarith
  have hpos : 0 < 1 - (lam : ℝ) := sub_pos.mpr (h1)
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hE := block_entropy L hL (digits n lam) t N _
    (initial_cover n h0 h1 (t 0) K hK)
    hsep
  have hcard : (Ico 0 ((2 : ℤ) ^ t 0 * K)).card = 2 ^ t 0 * K := by
    rw [Int.card_Ico, sub_zero]; norm_cast
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) hK'.ne',
    log_pow, show totalEntropy L = _ from coin_entropy hp hp' n] at hE
  have hh := le_trans (le_sub_iff_add_le.mpr hsurplus) hE
  obtain ⟨j,hj,r,hr,hm,he⟩ := window_pair L hL (digits n lam) t ht (range N)
    (nonempty_range_iff.mpr hN.ne') u hu (by rwa [card_range])
  refine ⟨j,mem_range.mp hj,r,hr,hm.mono (fun _ _ h => ⟨separated_cells h.2, same_cell h.1⟩),?_⟩
  simpa using he

end
end Astra.Information
#print axioms Astra.Information.binary_block
