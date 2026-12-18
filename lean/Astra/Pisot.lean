import Astra.Product
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Trace.Basic

/-!
# The obstruction from contracting conjugates

We use a frequency convention in which the absolute Fourier product is
∏ |cos (π t / a^j)|. At t = a^n its factors split into two one-sided
products. Convergence to a nonzero limit requires excluding zero factors
in *both* directions. The exception at a = 2 occurs on the negative side.
-/
open Filter Finset Real Polynomial IntermediateField
open scoped Topology Classical
namespace Astra

private theorem integral_not_half {x : ℝ} (hx : IsIntegral ℤ (x : ℂ)) :
    cos (x * π) ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hz
  have he : x = (2 * (k : ℝ) + 1) / 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith only [hk]
  let q : ℚ := (2 * (k : ℚ) + 1) / 2
  have hc : algebraMap ℚ ℂ q = (x : ℂ) := by
    rw [he]
    simp [q]
  rw [← hc, isIntegral_algebraMap_iff] at hx
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  change (m : ℚ) = (2 * (k : ℚ) + 1) / 2 at hm
  have : m * 2 = 2 * k + 1 := by exact_mod_cast (eq_div_iff (by norm_num)).mp hm
  omega

private theorem trace_formula {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (hi : IsIntegral ℤ x) (i : K →ₐ[ℚ] ℂ) (n : ℕ) :
    ∃ m : ℤ, (m : ℂ) = (i x) ^ n +
      ∑ σ ∈ univ.erase i, (σ x) ^ n := by
  have ht := Algebra.isIntegral_trace (L := ℚ) (hi.pow n)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  refine ⟨m, ?_⟩
  have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x ^ n)
  rw [← hm] at e
  simp only [map_pow, eq_intCast, map_intCast] at e
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  exact e

set_option maxHeartbeats 800000 in
/-- The trace gives integer approximations with summable total error.
The same argument detects whether a positive power can equal two. -/
private theorem trace_estimates {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (hi : IsIntegral ℤ x) (i : K →ₐ[ℚ] ℂ) {a : ℝ} (ha : 1 < a)
    (hix : i x = (a : ℂ)) (hcon : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ i → ‖σ x‖ < 1) :
    (∃ m : ℕ → ℤ, Summable fun n => |a ^ n - (m n : ℝ)|) ∧
    (∀ n : ℕ, a ^ n = 2 → a = 2) := by
  classical
  choose m hm using trace_formula hi i
  constructor
  · refine ⟨m, ?_⟩
    have hs : Summable (fun n : ℕ => ∑ σ ∈ univ.erase i, ‖σ x‖ ^ n) :=
      summable_sum (f := fun (σ : K →ₐ[ℚ] ℂ) (n : ℕ) => ‖σ x‖ ^ n) fun σ hσ =>
        summable_geometric_of_lt_one (norm_nonneg _) (hcon σ (mem_erase.mp hσ).1)
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hs
    intro n
    have h := hm n
    rw [hix] at h
    rw [abs_sub_comm, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
      Complex.ofReal_intCast, Complex.ofReal_pow, h, add_sub_cancel_left]
    simpa only [norm_pow] using norm_sum_le (univ.erase i) (fun σ => (σ x) ^ n)
  · intro n hn
    have hpow : x ^ n = 2 := by
      apply i.injective
      change i (x ^ n) = i 2
      rw [map_pow, hix, ← Complex.ofReal_pow, hn, map_ofNat]
      simp
    have empty : univ.erase i = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro σ hσ
      have h := pow_le_one₀ (norm_nonneg _) (hcon σ (mem_erase.mp hσ).1).le (n := n)
      rw [← norm_pow, ← map_pow, hpow, map_ofNat] at h
      norm_num at h
    have e := hm 1
    rw [empty, sum_empty, add_zero, pow_one, hix] at e
    have ha2 : 2 ≤ a := by
      have eq : (m 1 : ℝ) = a := by exact_mod_cast e
      have hm1 : 1 < m 1 := by exact_mod_cast (show (1 : ℝ) < m 1 by linarith)
      rw [← eq]
      exact_mod_cast (show 2 ≤ m 1 by omega)
    have hn' : n ≠ 0 := by intro h; simp [h] at hn
    exact le_antisymm ((le_self_pow₀ ha.le hn').trans_eq hn) ha2

theorem pisot_estimates {p : ℤ[X]} {a : ℝ} (ha : 1 < a)
    (hz : (a : ℂ) ∈ p.aroots ℂ) (hi : Inside p a) :
    (∃ m : ℕ → ℤ, Summable fun n => |a ^ n - (m n : ℝ)|) ∧
    (∀ n : ℕ, a ^ n = 2 → a = 2) := by
  have hint : IsIntegral ℤ (a : ℂ) := ⟨p, hi.1, (mem_aroots.mp hz).2⟩
  have hq : IsIntegral ℚ (a : ℂ) := hint.tower_top
  let K := ℚ⟮(a : ℂ)⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hq
  let x : K := AdjoinSimple.gen ℚ (a : ℂ)
  have hx : aeval x p = 0 := by
    apply (K.val.restrictScalars ℤ).injective
    change (K.val.restrictScalars ℤ) (aeval x p) = (K.val.restrictScalars ℤ) 0
    rw [map_zero, ← aeval_algHom_apply (K.val.restrictScalars ℤ) x p]
    exact (mem_aroots.mp hz).2
  have hxi : IsIntegral ℤ x := ⟨p, hi.1, hx⟩
  refine trace_estimates hxi K.val ha rfl ?_
  intro σ hσ
  apply hi.2
  · refine mem_aroots.mpr ⟨hi.1.ne_zero, ?_⟩
    change aeval ((σ.restrictScalars ℤ) x) p = 0
    rw [aeval_algHom_apply, hx, map_zero]
  · intro he
    exact hσ ((adjoin.powerBasis hq).algHom_ext (by rw [adjoin.powerBasis_gen]; exact he))

private theorem reciprocal_factor_pos {a : ℝ} (ha : 1 < a) (h : ∀ n : ℕ, a ^ n ≠ 2)
    (j : ℕ) : 0 < factor (1 / a ^ j) := by
  apply abs_pos.mpr
  intro hz
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hz
  have he : 1 / a ^ j = (2 * (k : ℝ) + 1) / 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith only [hk]
  have hp : 1 ≤ a ^ j := one_le_pow₀ ha.le
  have hlo : (0 : ℝ) < 1 / a ^ j := by positivity
  have hhi : (1 : ℝ) / a ^ j ≤ 1 := div_le_self (by norm_num) hp
  have hl : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hu : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  rw [show k = 0 by omega, Int.cast_zero] at he
  apply h j
  field_simp at he
  linarith

/-- Explicit nondecay on a geometric progression of frequencies. -/
theorem pisot_nondecay {p : ℤ[X]} {a : ℝ} (ha : 1 < a)
    (hz : (a : ℂ) ∈ p.aroots ℂ) (hi : Inside p a) (hne : a ≠ 2) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => amplitude a (a ^ n)) atTop (𝓝 L) := by
  obtain ⟨⟨m, hm⟩, he⟩ := pisot_estimates ha hz hi
  have hint : IsIntegral ℤ (a : ℂ) := ⟨p, hi.1, (mem_aroots.mp hz).2⟩
  have hpos (j : ℕ) : 0 < factor (a ^ (j+1)) :=
    abs_pos.mpr (integral_not_half (by rw [Complex.ofReal_pow]; exact hint.pow _))
  have hs := (summable_nat_add_iff 1).mpr (factor_log hm)
  have hh := (Real.hasProd_of_hasSum_log hpos hs.hasSum).tendsto_prod_nat
  have h0 : 0 < amplitude a 1 := by
    unfold amplitude
    rw [← Real.rexp_tsum_eq_tprod (reciprocal_factor_pos ha (fun n h => hne (he n h)))
      (factor_log (m := fun _ => 0) (inv_approx ha 1))]
    exact Real.exp_pos _
  refine ⟨exp (∑' j : ℕ, log (factor (a ^ (j+1)))) * amplitude a 1, mul_pos (exp_pos _) h0, ?_⟩
  simp_rw [amplitude_tail ha]
  exact hh.mul_const _

theorem pisot_not_rapid {p : ℤ[X]} {a : ℝ} (ha : 1 < a)
    (hz : (a : ℂ) ∈ p.aroots ℂ) (hi : Inside p a) (hne : a ≠ 2) :
    ¬ RapidLog (amplitude a) := by
  intro h
  obtain ⟨L, hL, ht⟩ := pisot_nondecay ha hz hi hne
  obtain ⟨R, hr⟩ := h 1 one_pos
  have hpow := tendsto_pow_atTop_atTop_of_one_lt ha
  have hlarge := tendsto_abs_atTop_atTop.comp hpow
  have hsmall := tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hlarge)
  obtain ⟨n, h1, h2, h3⟩ := ((ht.eventually_const_lt (half_lt_self hL)).and
    ((hlarge.eventually_ge_atTop R).and (hsmall.eventually_lt_const (half_pos hL)))).exists
  have h4 := hr (a ^ n) h2
  rw [Real.rpow_neg_one] at h4
  exact (lt_irrefl _) ((h1.trans_le h4).trans h3)

end Astra
#print axioms Astra.pisot_estimates
#print axioms Astra.pisot_nondecay
#print axioms Astra.pisot_not_rapid
