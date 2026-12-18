import Renyi.MCut

/-! # A finite entropy certificate from one cut -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {D K : ℝ}

namespace Code
variable (C : Code T)

def meanRate (P : Measure Ω) := ∫ x, C.localRate P x ∂P

lemma slope (hT : MeasurePreserving T P P) (hm : 0 < m) :
    Tendsto (fun k : ℕ => C.H P (m*k) / k) atTop (𝓝 (m*C.meanRate P)) := by
  have ht : Tendsto (fun k => m*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id
  refine (((C.mean_integral hT).comp ht).const_mul (m:ℝ)).congr fun k => ?_
  simp only [Function.comp_apply,info,integral_div,Nat.cast_mul]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]
  rfl

theorem mean_le (hT : MeasurePreserving T P P) (hm : 0 < m) :
    m*C.meanRate P ≤ C.H P m := by
  refine le_of_tendsto (C.slope hT hm) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [Nat.mul_succ,Nat.cast_succ]
    linarith [C.subadd hT (m*k) m]

theorem certificate (hT : MeasurePreserving T P P) (hm : 0 < m)
    (hK : 1 ≤ K) (hk : C.Boundary m K) (hD : 1 ≤ D) (hd : C.Decoupled P m D) :
    C.H P m - log K - log D ≤ m*C.meanRate P ∧ m*C.meanRate P ≤ C.H P m := by
  refine ⟨ge_of_tendsto (C.slope hT hm) ?_,C.mean_le hT hm⟩
  filter_upwards [eventually_gt_atTop 0] with k hh
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  induction k, hh using Nat.le_induction with
  | base =>
    rw [Nat.mul_one,Nat.cast_one,mul_one]
    linarith [log_nonneg hK,log_nonneg hD]
  | succ k _ ih =>
    rw [Nat.mul_succ,add_comm (m*k),Nat.cast_succ]
    linarith [C.near_add hT (zero_lt_one.trans_le hK) hk (zero_lt_one.trans_le hD) hd (m*k)]

end Code

variable {d : Ω → ℝ} {l : ℝ}

theorem entropy_upper (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hm : 0 < m) :
    entropyRate P T d l ≤ entropy P T d l m / m := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]
  exact (observeCode hT.measurable hd hf hl).mean_le hT hm

theorem rate_infimum (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) :
    entropyRate P T d l = ⨅ n : ℕ, entropy P T d l (n+1) / (n+1:ℝ) := by
  let f (n : ℕ) := entropy P T d l (n+1) / (n+1:ℝ)
  have he (n : ℕ) : entropyRate P T d l ≤ f n := by
    simpa only [f,Nat.cast_succ] using entropy_upper hT hd hf hl (Nat.succ_pos n)
  have hb : BddBelow (Set.range f) := ⟨_,Set.forall_mem_range.mpr he⟩
  refine le_antisymm (le_ciInf he) (ge_of_tendsto
    ((mean hT hd hf hl).1.comp (tendsto_add_atTop_nat 1)) ?_)
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  exact ciInf_le hb n

end
end Astra.Stationary
#print axioms Astra.Stationary.rate_infimum
