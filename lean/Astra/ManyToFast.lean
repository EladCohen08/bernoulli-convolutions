import Astra.Bridge
import Astra.SparseGoal

/-! # Arbitrarily large logarithmic deviation counts suffice for Sahlsten's question

No quantitative dependence of the starting scale on the exponent is required.
-/
open Polynomial Real MeasureTheory
namespace Astra.Fourier

theorem fast_of_many {a : ℝ} {F : ℤ[X]} (h : AlgBase a F)
    (har : ManyDeviations a F) : FastDecay a := by
  apply fast_of_radian h.one_lt
  intro A hA
  obtain ⟨hq,hq0⟩ := cos_pi_div_lt_one h.two_le_coeffSum
  let q := cos (π / coeffSum F)
  have hq1 : 0 < 1 - q := sub_pos.mpr hq
  obtain ⟨N₀,h₀⟩ := har (2*A/(1-q)) (by positivity)
  have ha := h.one_lt
  have hla := log_pos ha
  have hlp := log_pos (show 1 < π by linarith [pi_gt_three])
  obtain ⟨K,hK⟩ := exists_nat_gt (2 + log π + 2 * log a)
  let m := max N₀ K
  refine ⟨max (π*a^m) (exp 1),fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp ht
  have hπ : π ≤ |t| := (le_mul_of_one_le_right pi_pos.le (one_le_pow₀ ha.le)).trans h1
  obtain ⟨N,ξ,hξ,hξ',htN,_,hN⟩ := exists_scale ha hπ
  have hm : m ≤ N := by
    by_contra! hlt
    have hh := hN.trans_le (pow_le_pow_right₀ ha.le (show N+1 ≤ m from hlt))
    rw [div_lt_iff₀ pi_pos] at hh
    linarith
  have hKN : (K:ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ K).trans hm
  have hn : 1 < (N:ℝ) := by linarith
  have ht0 := (exp_pos 1).trans_le h2
  have ht1 : 1 ≤ log |t| := (le_log_iff_exp_le ht0).mpr h2
  have htl : log |t| ≤ (N:ℝ)^2 := by
    rw [div_lt_iff₀ pi_pos] at hN
    have hu := log_lt_log ht0 hN
    rw [log_mul (by positivity) pi_pos.ne',log_pow,Nat.cast_add,Nat.cast_one] at hu
    have hb : log π + 2 * log a ≤ N := by linarith
    linarith only [hu,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hn.le hlp.le,mul_le_mul_of_nonneg_right hn.le hla.le]
  have hu := log_le_log (by linarith) htl
  rw [log_pow,Nat.cast_ofNat] at hu
  have hcount := h₀ N ((le_max_left _ _).trans hm) ξ ⟨hξ,hξ'.le⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hq1] at hcount
  let k := (devSet a ξ (1 / coeffSum F) N).card
  have hv : 2*A*log N ≤ k * (1-q) := hcount
  refine (norm_charFun_le_cos_pow ha h.two_le_coeffSum htN).trans
    ((pow_le_pow_left₀ hq0 (show q ≤ exp (q-1) by linarith [add_one_le_exp (q-1)]) k).trans ?_)
  rw [← exp_nat_mul,rpow_def_of_pos (show 0 < log |t| by linarith),exp_le_exp]
  linarith only [hv,mul_le_mul_of_nonneg_left hu hA.le]

end Astra.Fourier
#print axioms Astra.Fourier.fast_of_many
