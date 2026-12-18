import Renyi.MObservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform integrability of the information per digit -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    (P : Measure Ω) [IsProbabilityMeasure P]

lemma read_expansion (n : ℕ) (g : ℝ → ℝ) :
    (fun x => g (C.read n x)) =
      fun x => ∑ z ∈ C.pool n, {y | C.read n y = z}.indicator (fun _ => g z) x := by
  funext x
  rw [sum_eq_single_of_mem _ (C.mem n x)]
  · exact (Set.indicator_of_mem (show x ∈ {y | C.read n y = C.read n x} from rfl) (fun _ => g (C.read n x))).symm
  exact fun z _ hz => Set.indicator_of_notMem (show x ∉ {y | C.read n y = z} from Ne.symm hz) _

lemma integrable_read (n : ℕ) (g : ℝ → ℝ) : Integrable (fun x => g (C.read n x)) P := by
  rw [C.read_expansion n g]
  exact integrable_finsetSum _ (fun z _ => (integrable_const _).indicator (C.event_meas n z))

lemma expectation (n : ℕ) (g : ℝ → ℝ) :
    (∫ x, g (C.read n x) ∂P) = ∑ z ∈ C.pool n, C.mass P n z * g z := by
  rw [C.read_expansion n g,integral_finsetSum]
  · apply sum_congr rfl
    intro z _
    rw [integral_indicator_const _ (C.event_meas n z),smul_eq_mul]
    rfl
  exact fun z _ => (integrable_const _).indicator (C.event_meas n z)

lemma integrable_info (n : ℕ) : Integrable (C.info P n) P :=
  C.integrable_read P n (fun z => -log (C.mass P n z)/n)

omit [IsProbabilityMeasure P] in
lemma tail_bound {n : ℕ} (hn : 0 < n) (z : ℝ) :
    C.mass P n z * max 0 (-log (C.mass P n z)/n-(C.size+1)) ≤ exp (-((C.size+1)*n)) := by
  let p := C.mass P n z
  let L := C.size+1
  change p * max 0 (-log p/n-L) ≤ exp (-(L*n))
  have hp : 0 ≤ p := measureReal_nonneg
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact (exp_pos _).le
  rw [mul_max_of_nonneg _ _ hp,mul_zero,max_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  by_cases ha : 0 ≤ -log p/n - L
  · have he := le_mul_of_one_le_right ha (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at he
    refine (mul_le_mul_of_nonneg_left ((he.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)) hp).trans_eq ?_
    conv_lhs => lhs; rw [← exp_log h]
    rw [← exp_add]
    congr 1
    ring
  exact (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge ha)).trans (exp_pos _).le

theorem excess {n : ℕ} (hn : 0 < n) :
    (∫ x, max 0 (C.info P n x-(C.size+1)) ∂P) ≤ exp (-(n:ℝ)) := by
  rw [show (fun x => max 0 (C.info P n x-(C.size+1))) = fun x =>
    max 0 (-log (C.mass P n (C.read n x))/n-(C.size+1)) from rfl,
    C.expectation P n (fun z => max 0 (-log (C.mass P n z)/n-(C.size+1)))]
  refine (sum_le_sum (fun z _ => C.tail_bound P hn z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (C.count n) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end
end Astra.Stationary.Code
