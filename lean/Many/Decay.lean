import Many.Factors

open MeasureTheory Filter Real
open scoped Classical Topology
namespace Astra.Many
open Information
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)
variable [MeasurableSpace α] [MeasurableSingletonClass α]

open Density Polynomial Finset
theorem biased_decay {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F)
    : FourierDecay (law A a⁻¹) := by
  let lam := a⁻¹
  have h0 : 0 < lam := inv_pos.mpr h.α_pos
  have h1 : lam < 1 := inv_lt_one_of_one_lt₀ h.one_lt
  let δ := 1 / Fourier.coeffSum F
  have hδ : 0 < δ := one_div_pos.mpr (by linarith [h.two_le_coeffSum])
  let β := a
  have hβ1 : 1 < β := h.one_lt
  have hβ0 : 0 < β := h.α_pos
  set δ' := min δ (1 / 4) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 4 := min_le_right _ _
  set ρ := 1 - 8 * A.p A.left * A.p A.right * δ' ^ 2 with hρ
  have hpp := mul_pos (A.pos A.left) (A.pos A.right)
  have hs (i) : A.p i ≤ 1 := (Finset.single_le_sum (fun j _ => (A.pos j).le) (Finset.mem_univ i)).trans_eq A.total
  have hpp' := mul_le_mul (hs A.left) (hs A.right) (A.pos _).le zero_le_one
  have hρ1 : ρ < 1 := by
    have : 0 < 8 * A.p A.left * A.p A.right * δ' ^ 2 := by
      have := mul_pos hpp (pow_pos hδ'0 2); nlinarith
    linarith
  have hρ0 : 0 < ρ := by
    have : δ' ^ 2 ≤ 1 / 16 := by nlinarith
    have : 8 * A.p A.left * A.p A.right * δ' ^ 2 ≤ 1 / 2 := by nlinarith
    linarith
  set κ := -Real.log ρ with hκ
  have hκ0 : 0 < κ := by rw [hκ, neg_pos]; exact Real.log_neg hρ0 hρ1
  intro R
  let c := 2 * ((R : ℝ) + 1) / κ
  have hc : 0 < c := by positivity
  obtain ⟨N0,hN⟩ := h.many c hc
  set K := Real.log (2 + 2 * π) + Real.log β with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (2 + 2 * π) := Real.log_nonneg (by linarith [Real.pi_pos])
    have : 0 ≤ Real.log β := Real.log_nonneg hβ1.le
    linarith
  set M := max N0 1 with hM
  set T0 := 2 * π * β ^ (M + 1) with hT0
  refine ⟨max (Real.log (2 + T0) ^ R) (K ^ R * 2 ^ R), fun t => ?_⟩
  have hlog2 : 0 < Real.log (2 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
  -- reduce to `t = 2π u` with `u = |t|/(2π) ≥ 0`
  set u := |t| / (2 * π) with hu
  have hu0 : 0 ≤ u := by positivity
  have hnorm : ‖charFun (law A lam) t‖ =
      ‖charFun (law A lam) (2 * π * u)‖ := by
    have h2u : 2 * π * u = |t| := by rw [hu]; field_simp
    rw [h2u]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, charFun_neg, Complex.norm_conj]
  have hcf1 : ‖charFun (law A lam) t‖ ≤ 1 := norm_charFun_le_one _
  by_cases hsmall : |t| < T0
  · -- small frequencies
    refine le_max_of_le_left ?_
    calc ‖charFun (law A lam) t‖ * Real.log (2 + |t|) ^ R
        ≤ 1 * Real.log (2 + T0) ^ R := by
          apply mul_le_mul hcf1 _ (by positivity) zero_le_one
          exact pow_le_pow_left₀ hlog2.le
            (Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)) R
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
    set S := Fourier.devSet β ξ δ N with hS
    have hcount : c * Real.log N ≤ S.card := hN N hN0' ξ ⟨hξ1,hξ2⟩
    set T := S.image (fun j => N - j) with hT
    have hTcard : T.card = S.card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj hij
      simp only [hS, Fourier.devSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hj
      simp only at hij
      omega
    have hTmem : ∀ k ∈ T, δ' ≤ distZ (u * lam ^ k) := by
      intro k hk
      rw [hT, Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      rw [hS, Fourier.devSet, Finset.mem_filter, Finset.mem_Icc] at hj
      have heq : u * lam ^ (N - j) = ξ * β ^ j := by
        have hjN : j ≤ N := hj.1.2
        have hl : lam ^ (N - j) = lam ^ N / lam ^ j := by
          rw [eq_div_iff (pow_pos h0 j).ne', ← pow_add, Nat.sub_add_cancel hjN]
        have ha0 := h.α_pos
        simp only [hl, hξ, β, lam, inv_pow]
        field_simp
      rw [heq]; exact (min_le_left δ (1/4)).trans hj.2
    have hsq := count A h0.le h1 u δ' hδ'0.le T hTmem
    rw [hTcard] at hsq
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1')
    have hcf : ‖charFun (law A lam) t‖ ≤ Real.exp (-((R:ℝ) * Real.log N)) := by
      rw [hnorm]
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp
      refine hsq.trans ?_
      have hk := mul_le_mul_of_nonneg_left hcount hκ0.le
      have he : κ * c = 2 * ((R:ℝ)+1) := by unfold c; field_simp
      rw [← mul_assoc, he] at hk
      conv_lhs => rw [← Real.exp_log (pow_pos hρ0 S.card), Real.log_pow]
      rw [← Real.exp_nat_mul, Real.exp_le_exp, show Real.log ρ = -κ by simp [hκ]]
      push_cast
      linarith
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
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
    have hLA : Real.log (2 + |t|) ^ R ≤ K ^ R * 2 ^ R * Real.exp (R * Real.log N) := by
      have h2N : (N : ℝ) + 1 ≤ 2 * N := by linarith
      refine (pow_le_pow_left₀ hlog2.le (hL.trans (mul_le_mul_of_nonneg_left h2N hK0)) R).trans ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : (0:ℝ) < N), mul_pow, mul_pow, mul_assoc]
    refine (mul_le_mul hcf hLA (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]

end
end Astra.Many
#print axioms Astra.Many.biased_decay
