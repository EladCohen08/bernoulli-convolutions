import Astra.Sahlsten
import Astra.DensityResult

/-! # Binary sums in algebraic bases with no exact overlaps

The exponential separation argument adapts AlgebraicSeparation to
arbitrary distinct finite sums. The Fourier estimate adapts Density.Decay
to an arbitrarily large multiple of log N, chosen after the desired
decay exponent. No uniform threshold in the exponent is needed.
-/
open NumberField Height Real IntermediateField Finset Polynomial
open MeasureTheory ProbabilityTheory Filter
namespace Astra.Density
noncomputable section

/-- Different length-n binary words have different values at λ. -/
def NoOverlap (lam : ℝ) : Prop :=
  ∀ (n : ℕ) (u b : ℕ → Bool), (∃ i < n, u i ≠ b i) →
    ∑ i ∈ range n, lam ^ i * dig (u i) ≠ ∑ i ∈ range n, lam ^ i * dig (b i)

namespace Distinct
variable {K : Type*} [Field K] [NumberField K]

private def difference (x : K) (n : ℕ) (a b : ℕ → Bool) :=
  ∑ i ∈ range n, x^i * (dif a b i : K)

omit [NumberField K] in
private lemma horner (x : K) (n : ℕ) (a b : ℕ → Bool) :
    difference x (n+1) a b =
      x * difference x n (a ·.succ) (b ·.succ) + (dif a b 0 : K) := by
  unfold difference
  rw [sum_range_succ', mul_sum,pow_zero,one_mul]
  simp only [dif,pow_succ',mul_assoc,Nat.succ_eq_add_one]

private lemma linear_height (x : K) (n : ℕ) (a b : ℕ → Bool) :
    logHeight₁ (difference x n a b) ≤
      (totalWeight K * log 2 + logHeight₁ x) * n := by
  induction n generalizing a b with
  | zero => simp [difference]
  | succ n ih =>
    rw [horner,Nat.cast_succ]
    have hd : logHeight₁ (dif a b 0 : K) = 0 := by
      unfold dif
      cases a 0 <;> cases b 0 <;> simp
    refine (logHeight₁_add_le _ _).trans ?_
    linarith only [hd,logHeight₁_mul_le x (difference x n (a ·.succ) (b ·.succ)),
      ih (a ·.succ) (b ·.succ)]

private lemma value_le_exp (x : K) (w : InfinitePlace K) : w x ≤ exp (logHeight₁ x) := by
  refine (Fourier.le_exp_posLog (apply_nonneg w x)).trans (exp_le_exp.mpr ?_)
  rw [Fourier.logHeight₁_eq_psum, Fourier.psum]
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  exact (le_mul_of_one_le_left posLog_nonneg hw).trans
    ((single_le_sum (f := fun v : InfinitePlace K => (v.mult:ℝ) * log⁺ (v x))
      (fun _ _ => mul_nonneg (by positivity) posLog_nonneg) (mem_univ w)).trans
      (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)))

/-- A distinct sum cannot be arbitrarily small at the real place. -/
theorem separated {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F)
    (hd : NoOverlap a⁻¹) : ExpSeparated a⁻¹ := by
  let := h.nf
  let z := AdjoinSimple.gen ℚ a
  refine ⟨totalWeight ℚ⟮a⟯ * log 2 + logHeight₁ z⁻¹,fun n u b he => ?_⟩
  let y := difference z⁻¹ n u b
  let f := algebraMap ℚ⟮a⟯ ℝ
  have heq : f y = ∑ i ∈ range n, a⁻¹ ^ i * dig (u i) - ∑ i ∈ range n, a⁻¹ ^ i * dig (b i) := by
    simp only [f,y,difference,z,map_sum,map_mul,map_pow,map_inv₀,AdjoinSimple.algebraMap_gen,
      map_intCast,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [dif,dig,mul_sub]
  have hf : f y ≠ 0 := by rw [heq]; exact sub_ne_zero.mpr (hd n u b he)
  rw [← heq,neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) (abs_pos.mpr hf)]
  have hu := value_le_exp y⁻¹ (InfinitePlace.mk (Fourier.AlgBase.φ0 a))
  rw [logHeight₁_inv,InfinitePlace.apply] at hu
  have hw : ‖Fourier.AlgBase.φ0 a y⁻¹‖ = |f y|⁻¹ := by
    simp [Fourier.AlgBase.φ0,f]
  rw [hw] at hu
  exact hu.trans (exp_le_exp.mpr (linear_height z⁻¹ n u b))

end Distinct

/-- Arbitrarily large logarithmic counts give decay for every nontrivial bias.
We use all indices from 1 to N, including the last. -/
theorem biased_decay {a p : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F)
    (hp0 : 0 < p) (hp1 : p < 1) : FourierDecay (bernoulliConv a⁻¹ p) := by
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
  intro A
  let c := 2 * ((A : ℝ) + 1) / κ
  have hc : 0 < c := by positivity
  obtain ⟨N0,hN⟩ := h.many c hc
  set K := Real.log (2 + 2 * π) + Real.log β with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (2 + 2 * π) := Real.log_nonneg (by linarith [Real.pi_pos])
    have : 0 ≤ Real.log β := Real.log_nonneg hβ1.le
    linarith
  set M := max N0 1 with hM
  set T0 := 2 * π * β ^ (M + 1) with hT0
  refine ⟨max (Real.log (2 + T0) ^ A) (K ^ A * 2 ^ A), fun t => ?_⟩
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
    have hsq := sq_norm_charFun_le h0.le h1 hp0.le hp1.le u δ' hδ'0.le T hTmem
    rw [hTcard] at hsq
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1')
    have hcf : ‖charFun (bernoulliConv lam p) t‖ ≤ Real.exp (-((A:ℝ) * Real.log N)) := by
      rw [hnorm]
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp
      refine hsq.trans ?_
      have hk := mul_le_mul_of_nonneg_left hcount hκ0.le
      have he : κ * c = 2 * ((A:ℝ)+1) := by unfold c; field_simp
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
    have hLA : Real.log (2 + |t|) ^ A ≤ K ^ A * 2 ^ A * Real.exp (A * Real.log N) := by
      have h2N : (N : ℝ) + 1 ≤ 2 * N := by linarith
      refine (pow_le_pow_left₀ hlog2.le (hL.trans (mul_le_mul_of_nonneg_left h2N hK0)) A).trans ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : (0:ℝ) < N), mul_pow, mul_pow, mul_assoc]
    refine (mul_le_mul hcf hLA (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]

end
end Astra.Density

namespace Astra
open Density

/-- The entropy threshold holds also for monic bases in the range
1 < a < 2 with no finite binary coincidences, excluding Pisot and Salem. -/
theorem distinct_density_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a)
    (hd : NoOverlap a⁻¹) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    bernoulliConv a⁻¹ p ≪ volume ↔ log a < binEntropy p := by
  obtain ⟨P,hir,hpP,hz⟩ := integer_polynomial halg
  have he : aeval a P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  have h : Fourier.AlgBase a P := ⟨ha, hir, hpP, he, mahler_gap ha hpP hz
    (fun h => hi ⟨ha,P,hir,hz,h⟩) (fun h => hs ⟨ha,P,hir,hz,h⟩)⟩
  have hl : 1/2 < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) h.α_pos]
    exact ha'
  have hu := inv_lt_one_of_one_lt₀ ha
  constructor
  · intro hμ
    simpa using entropy_gt_of_ac hl hu hp hp' hμ
  intro hsur
  exact Analysis.analytic_binary _ _ (inv_pos.mpr h.α_pos) hu hp hp'
    (Distinct.separated h hd) (by simpa using hsur) (biased_decay h hp hp')

end Astra
#print axioms Astra.Density.Distinct.separated
#print axioms Astra.Density.biased_decay
#print axioms Astra.distinct_density_iff
