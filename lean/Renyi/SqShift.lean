import Renyi.SqCode

/-! # Translating arithmetic windows without negative natural exponents -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β d x y C : ℝ} {k : ℝ → ℝ}

lemma normalize_gap (hb : 1 < β) :
    ∃ r K : ℕ, ∀ z : ℝ, 1/8 ≤ |z| → |z| ≤ 2*β →
      ∃ q : ℕ, ∃ ξ : ℝ, q ≤ K ∧ 1 ≤ ξ ∧ ξ ≤ β ∧
        ∀ t ≥ K, gap (β^(t+r-q) * z) = gap (ξ * β^t) := by
  have h0 : 0 < β := by linarith
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (8:ℝ) hb
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (β^r*(2*β)) hb
  refine ⟨r,K,fun z hz hz' => ?_⟩
  have ht : 1 ≤ β^r * |z| := by nlinarith
  obtain ⟨q,hq,hq'⟩ := exists_nat_pow_near ht hb
  have hle : q ≤ K := by
    by_contra! he
    have h := pow_le_pow_right₀ hb.le he.le
    linarith only [h,hK,hq,mul_le_mul_of_nonneg_left hz' (by positivity : (0:ℝ) ≤ β^r)]
  refine ⟨q,β^r * |z| / β^q,hle,(one_le_div (by positivity)).mpr hq,
    (div_le_iff₀ (by positivity)).mpr (hq'.le.trans_eq (pow_succ' ..)),?_⟩
  intro t he
  have he' : |β^(t+r-q)*z| = β^r * |z| / β^q * β^t := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < β^(t+r-q)),pow_sub₀ _ h0.ne',pow_add]
    · field_simp
    omega
  rw [← he']
  rcases le_total 0 (β^(t+r-q)*z) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,gap_neg]

lemma cost_difference (hc : Controls k C) (h : 0 < d) (hh : d ≤ gap (x-y)) :
    d^2 ≤ 2*C*(k x + k y) := by
  have hu := pow_le_pow_left₀ h.le (hh.trans (gap_sub x y)) 2
  linarith only [hu,hc.lower x,hc.lower y,sq_nonneg (gap x - gap y)]

lemma window_scales {r K Λ l L0 e : ℕ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hΛ : Λ = ⌈8/p⌉₊+1)
    (hl : L0 + e + r + K + 1 ≤ l) :
    let B := Λ^2
    let I := B^(2*l)
    let L := Λ * I
    let s := ⌊p * L / 4⌋₊
    L0 ≤ L ∧ ∀ t ∈ Ico s (s+(L+e)), K ≤ t ∧
      ∀ q ≤ K, t+r-q ∈ bin B 0 l := by
  intro B I L s
  have h0 : 8 ≤ p * Λ := by
    have h1 := (div_le_iff₀ hp).mp (Nat.le_ceil (8/p))
    rw [hΛ]
    push_cast
    linarith
  have h1 : 8 ≤ (Λ:ℝ) := h0.trans (mul_le_of_le_one_left (by positivity) hp')
  have h2 : 8 ≤ Λ := by exact_mod_cast h1
  have hB : 2 ≤ B := by unfold B; nlinarith
  have hI : l ≤ I := by
    exact (Nat.lt_two_pow_self (n := l)).le.trans ((Nat.pow_le_pow_left hB l).trans
      (Nat.pow_le_pow_right (by omega) (by omega : l ≤ 2*l)))
  have hLI : I ≤ L := by unfold L; exact Nat.le_mul_of_pos_left _ (by omega)
  have hlo : 2 * I ≤ s := by
    apply Nat.le_floor
    unfold L
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg I : (0:ℝ) ≤ I)]
  have hhi : s ≤ L := by
    apply Nat.floor_le_of_le
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg L : (0:ℝ) ≤ L) hp',
      Nat.cast_nonneg (α := ℝ) L]
  refine ⟨by omega,fun t ht => ?_⟩
  obtain ⟨ht,ht'⟩ := mem_Ico.mp ht
  refine ⟨by omega,fun q hq => ?_⟩
  unfold bin
  rw [mem_Ico,zero_add,zero_add,pow_succ]
  have h3 : 8*L ≤ I*B := by unfold L B; nlinarith [Nat.mul_le_mul_right (I*Λ) h2]
  change I ≤ t+r-q ∧ t+r-q < I*B
  omega

end
end Astra.Square
