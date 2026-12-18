import Astra.Density.Fourier

/-!
# From the power lemma to Fourier decay faster than every power of `1/log`

`PowerLemma β δ` is the manuscript's Lemma 6 (`#{j < N : ‖ξ β^j‖_ℤ ≥ δ} ≫ (log N)²` uniformly in
`ξ ∈ [1, β]`). `FourierDecay ν` is the manuscript's hypothesis (1).
We prove `PowerLemma (1/λ) δ → FourierDecay (bernoulliConv λ p)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Complex
open scoped ENNReal

namespace Astra.Density

/-- The manuscript's Lemma 6, for base `β` and threshold `δ`. -/
def PowerLemma (β δ : ℝ) : Prop :=
  ∃ c > 0, ∃ N0 : ℕ, ∀ N ≥ N0, ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ β →
    c * Real.log N ^ 2 ≤ (((Finset.range N).filter (fun j => δ ≤ distZ (ξ * β ^ j))).card : ℝ)

/-- The manuscript's hypothesis (1): `|ν̂(t)| ≪_A (log (2+|t|))^{-A}` for every `A`. -/
def FourierDecay (ν : Measure ℝ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, ∀ t : ℝ, ‖charFun ν t‖ * Real.log (2 + |t|) ^ A ≤ C

lemma PowerLemma.mono {β δ δ' : ℝ} (h : PowerLemma β δ) (hδ : δ' ≤ δ) : PowerLemma β δ' := by
  obtain ⟨c, hc, N0, hN⟩ := h
  refine ⟨c, hc, N0, fun N hN' ξ h1 h2 => (hN N hN' ξ h1 h2).trans ?_⟩
  exact_mod_cast Finset.card_le_card (fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hδ.trans hj.2⟩)

lemma quad_bound (A a y : ℝ) (ha : 0 < a) : A * y - a * y ^ 2 ≤ A ^ 2 / (4 * a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * a * y - A)]

lemma final_bound (K a : ℝ) (A N : ℕ) (hK0 : 0 ≤ K) (ha : 0 < a) (hN : 1 ≤ N) (x L : ℝ)
    (hx : x ≤ Real.exp (-a * Real.log N ^ 2)) (hL0 : 0 ≤ L)
    (hL : L ≤ K * (N + 1)) :
    x * L ^ A ≤ K ^ A * 2 ^ A * Real.exp ((A : ℝ) ^ 2 / (4 * a)) := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLA : L ^ A ≤ K ^ A * 2 ^ A * Real.exp (A * Real.log N) := by
    have h2N : (N : ℝ) + 1 ≤ 2 * N := by linarith
    calc L ^ A ≤ (K * (N + 1)) ^ A := pow_le_pow_left₀ hL0 hL A
      _ ≤ (K * (2 * N)) ^ A := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left h2N hK0) A
      _ = K ^ A * 2 ^ A * Real.exp (A * Real.log N) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
  calc x * L ^ A ≤ Real.exp (-a * Real.log N ^ 2) * (K ^ A * 2 ^ A * Real.exp (A * Real.log N)) :=
        mul_le_mul hx hLA (by positivity) (Real.exp_pos _).le
    _ = K ^ A * 2 ^ A * Real.exp (A * Real.log N - a * Real.log N ^ 2) := by
        rw [show (A : ℝ) * Real.log N - a * Real.log N ^ 2 = -a * Real.log N ^ 2 + A * Real.log N by
          ring, Real.exp_add]; ring
    _ ≤ K ^ A * 2 ^ A * Real.exp ((A : ℝ) ^ 2 / (4 * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.2 (quad_bound _ _ _ ha)

/-- **Bridge.** The power lemma at base `1/λ` gives the Fourier decay (1). -/
theorem fourierDecay_of_power {lam p δ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hδ : 0 < δ) (hP : PowerLemma (1 / lam) δ) :
    FourierDecay (bernoulliConv lam p) := by
  set β := 1 / lam with hβdef
  have hβ1 : 1 < β := by rw [hβdef, lt_div_iff₀ h0]; linarith
  have hβ0 : 0 < β := by linarith
  set δ' := min δ (1 / 4) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨c, hc, N0, hN⟩ := hP.mono (min_le_left δ (1 / 4))
  set ρ := 1 - 16 * p * (1 - p) * δ' ^ 2 with hρ
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hpp' : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hρ1 : ρ < 1 := by
    have : 0 < 16 * p * (1 - p) * δ' ^ 2 := by
      have := mul_pos hpp (pow_pos hδ'0 2); nlinarith
    linarith
  have hρ0 : 0 < ρ := by
    have : δ' ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * p * (1 - p) * δ' ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  set κ := -Real.log ρ with hκ
  have hκ0 : 0 < κ := by rw [hκ, neg_pos]; exact Real.log_neg hρ0 hρ1
  set a := κ * c / 2 with ha
  have ha0 : 0 < a := by positivity
  intro A
  set K := Real.log (2 + 2 * π) + Real.log β with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (2 + 2 * π) := Real.log_nonneg (by linarith [Real.pi_pos])
    have : 0 ≤ Real.log β := Real.log_nonneg hβ1.le
    linarith
  set M := max N0 1 with hM
  set T0 := 2 * π * β ^ (M + 1) with hT0
  refine ⟨max (Real.log (2 + T0) ^ A) (K ^ A * 2 ^ A * Real.exp (A ^ 2 / (4 * a))), fun t => ?_⟩
  have hlog2 : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
  -- reduce to `t = 2π u` with `u = |t|/(2π) ≥ 0`
  set u := |t| / (2 * π) with hu
  have hu0 : 0 ≤ u := by positivity
  have hnorm : ‖charFun (bernoulliConv lam p) t‖ =
      ‖charFun (bernoulliConv lam p) (2 * π * u)‖ := by
    have h2u : 2 * π * u = |t| := by rw [hu]; field_simp
    rw [h2u]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, charFun_neg, Complex.norm_conj]
  have hcf1 : ‖charFun (bernoulliConv lam p) t‖ ≤ 1 := norm_charFun_le_one _
  by_cases hsmall : |t| < T0
  · -- small frequencies
    refine le_max_of_le_left ?_
    calc ‖charFun (bernoulliConv lam p) t‖ * Real.log (2 + |t|) ^ A
        ≤ 1 * Real.log (2 + T0) ^ A := by
          apply mul_le_mul hcf1 _ (by positivity) zero_le_one
          exact pow_le_pow_left₀ hlog2.le
            (Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)) A
      _ = _ := one_mul _
  · -- large frequencies
    push Not at hsmall
    refine le_max_of_le_right ?_
    have hu1 : 1 ≤ u := by
      rw [hu, le_div_iff₀ (by positivity)]
      have : 1 ≤ β ^ (M + 1) := one_le_pow₀ hβ1.le
      nlinarith [Real.pi_pos]
    obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hu1 hβ1
    have hNM : M ≤ N := by
      by_contra hlt
      push Not at hlt
      have : u < β ^ (M + 1) := hN2.trans_le (pow_le_pow_right₀ hβ1.le (by omega))
      have : |t| < T0 := by
        rw [hT0]
        have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * π)
        rw [hu] at this
        field_simp at this
        linarith
      linarith
    have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hNM
    have hN1' : 1 ≤ N := le_trans (le_max_right _ _) hNM
    set ξ := u / β ^ N with hξ
    have hβN : 0 < β ^ N := pow_pos hβ0 N
    have hξ1 : 1 ≤ ξ := by rw [hξ, le_div_iff₀ hβN]; linarith
    have hξ2 : ξ ≤ β := by
      rw [hξ, div_le_iff₀ hβN, ← pow_succ']; exact hN2.le
    set S := (Finset.range N).filter (fun j => δ' ≤ distZ (ξ * β ^ j)) with hS
    have hcount := hN N hN0' ξ hξ1 hξ2
    set T := S.image (fun j => N - j) with hT
    have hTcard : T.card = S.card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj hij
      simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      simp only at hij
      omega
    have hTmem : ∀ k ∈ T, δ' ≤ distZ (u * lam ^ k) := by
      intro k hk
      rw [hT, Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      rw [hS, Finset.mem_filter, Finset.mem_range] at hj
      have heq : u * lam ^ (N - j) = ξ * β ^ j := by
        rw [hξ, hβdef]
        have hjN : j ≤ N := hj.1.le
        have hl : lam ^ (N - j) = lam ^ N / lam ^ j := by
          rw [eq_div_iff (pow_pos h0 j).ne', ← pow_add, Nat.sub_add_cancel hjN]
        rw [hl, one_div, inv_pow, inv_pow]
        field_simp
      rw [heq]; exact hj.2
    have hsq := sq_norm_charFun_le h0.le h1 hp0.le hp1.le u δ' hδ'0.le T hTmem
    rw [hTcard] at hsq
    -- `ρ^{|S|} ≤ exp(-κ c (log N)^2)`
    have hρpow : ρ ^ S.card ≤ Real.exp (-(κ * c) * Real.log N ^ 2) := by
      have hlogρ : Real.log ρ = -κ := by rw [hκ]; ring
      have hk := mul_le_mul_of_nonneg_left hcount hκ0.le
      calc ρ ^ S.card = Real.exp (Real.log (ρ ^ S.card)) := (Real.exp_log (pow_pos hρ0 _)).symm
        _ = Real.exp (S.card * Real.log ρ) := by rw [Real.log_pow]
        _ ≤ Real.exp (-(κ * c) * Real.log N ^ 2) := by
          apply Real.exp_le_exp.2
          rw [hlogρ]
          linarith
    have hcf : ‖charFun (bernoulliConv lam p) t‖ ≤ Real.exp (-a * Real.log N) ^ 0 *
        Real.exp (-a * Real.log N ^ 2) := by
      rw [pow_zero, one_mul, hnorm]
      have h2 : ‖charFun (bernoulliConv lam p) (2 * π * u)‖ ^ 2 ≤
          Real.exp (-a * Real.log N ^ 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine hsq.trans (hρpow.trans (le_of_eq ?_))
        congr 1; rw [ha]; push_cast; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h2
    rw [pow_zero, one_mul] at hcf
    -- `log(2+|t|) ≤ K (N+1)`
    have hL : Real.log (2 + |t|) ≤ K * (N + 1) := by
      have ht' : |t| < 2 * π * β ^ (N + 1) := by
        have := mul_lt_mul_of_pos_left hN2 (by positivity : (0 : ℝ) < 2 * π)
        rw [hu] at this; field_simp at this; linarith
      have hb1 : 1 ≤ β ^ (N + 1) := one_le_pow₀ hβ1.le
      calc Real.log (2 + |t|) ≤ Real.log ((2 + 2 * π) * β ^ (N + 1)) := by
            apply Real.log_le_log (by linarith [abs_nonneg t])
            nlinarith [Real.pi_pos]
        _ = Real.log (2 + 2 * π) + (N + 1) * Real.log β := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ K * (N + 1) := by
            have : 0 ≤ Real.log (2 + 2 * π) := Real.log_nonneg (by linarith [Real.pi_pos])
            have : 0 ≤ Real.log β := Real.log_nonneg hβ1.le
            have : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
            rw [hK]; nlinarith
    exact final_bound K a A N hK0 ha0 hN1' _ _ hcf hlog2.le hL

end Astra.Density
