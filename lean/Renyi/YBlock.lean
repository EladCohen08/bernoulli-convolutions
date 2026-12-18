import Renyi.YSurplus

/-! # Regrouping exponentially fine observations -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}
open Resolution
variable {q : ℝ}
variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

lemma pair_bound (hq : 1 < q) (n : ℕ) (T : ℝ) :
    Resolution.moment C.A (l^2) q n T ≤ 5^(q-1) * Resolution.moment A l q (2*n) (T/C.b) := by
  let Y := fun x => T/C.b*(offset C n+C.b*val C.A n (l^2) x)
  have he : hist (wordLaw A (2*n)) (digit (T/C.b) (val A (2*n) l)) =
      hist (wordLaw C.A n) (fun x => ⌊Y x⌋) := by
    ext i
    exact grouped_expectation C n (fun v => flag (⌊T/C.b*v⌋ = i))
  unfold Resolution.moment
  apply Budget.en_le
  have hy := en_budget (wordLaw A (2*n)) (digit (T/C.b) (val A (2*n) l)) (by linarith : 0 < q)
  rw [he] at hy
  refine regrid hq Y (fun x => T*val C.A n (l^2) x) hy le_rfl (-(T/C.b*offset C n)) ?_
  intro x
  unfold Y
  have hp := C.pos
  field_simp
  ring

lemma surplus_pair (hq : 1 < q) {χ : ℝ} (h : Surplus A l q χ) :
    Surplus C.A (l^2) q (2*χ) := by
  obtain ⟨K,ε,_,he,hK⟩ := h
  obtain ⟨F,hF,hf⟩ := enlarge (K*2) (inv_pos.mpr C.pos) zero_lt_one
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  refine ⟨F,ε,hF,he,?_⟩
  filter_upwards [hf,ht.eventually hK,eventually_slope he (log (5^(q-1)))]
    with n hn h2 hc T hT
  have hv : exp (K*((2*n:ℕ):ℝ)) ≤ T/C.b := by
    rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,div_eq_mul_inv]
    exact (hn T hT).1
  refine (pair_bound C hq n T).trans ((mul_le_mul_of_nonneg_left (h2 _ hv) (by positivity)).trans ?_)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,
    Nat.cast_mul,Nat.cast_ofNat]
  linarith

end
end Astra.Oriented
