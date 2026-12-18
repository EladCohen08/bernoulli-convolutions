import Renyi.MMaximal

/-! # Finite observations that concatenate and allow suffix recovery -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Stationary
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω}

/-- A finite observation of a path may identify many words. Knowing the
long observation together with the first part recovers the second part. -/
structure Code (T : Ω → Ω) where
  read : ℕ → Ω → ℝ
  pool : ℕ → Finset ℝ
  mem : ∀ n x, read n x ∈ pool n
  meas : ∀ n, Measurable (read n)
  merge : ℕ → ℝ → ℝ → ℝ
  append : ∀ m n x, read (m+n) x = merge m (read m x) (read n (T^[m] x))
  cancel : ∀ m a, Function.Injective (merge m a)
  size : ℝ
  size_nn : 0 ≤ size
  count : ∀ n, ((pool n).card:ℝ) ≤ exp (size*n)

namespace Code
variable (C : Code T) (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}

/-- Probability of a label, with identical labels combined. -/
def mass (n : ℕ) (z : ℝ) := P.real {x | C.read n x = z}

def info (n : ℕ) (x : Ω) := -log (C.mass P n (C.read n x)) / n

def common (b : ℝ) (n : ℕ) :=
  (C.pool n).filter (fun z => exp (-(b*n)) ≤ C.mass P n z)

def bad (b : ℝ) (L M : ℕ) :=
  {x | ∀ m ∈ Icc L M, C.read m x ∉ C.common P b m}

lemma event_meas (n : ℕ) (z : ℝ) : MeasurableSet {x | C.read n x = z} :=
  (C.meas n) (measurableSet_singleton z)

omit [IsProbabilityMeasure P] in
lemma bad_meas (b : ℝ) (L M : ℕ) : MeasurableSet (C.bad P b L M) := by
  simp only [bad,Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (C.meas m) (C.common P b m).measurableSet.compl

omit [IsProbabilityMeasure P] in
lemma mass_meas (n : ℕ) : Measurable (fun x => C.mass P n (C.read n x)) := by
  have h : Set.Countable (Set.range (C.read n)) :=
    (C.pool n).countable_toSet.mono (by rintro _ ⟨x,rfl⟩; exact C.mem n x)
  let : Countable (Set.range (C.read n)) := h.to_subtype
  have hm : Measurable (fun x => (⟨C.read n x, x, rfl⟩ : Set.range (C.read n))) :=
    (C.meas n).subtype_mk
  exact (measurable_of_countable (fun z : Set.range (C.read n) => C.mass P n z)).comp hm

omit [IsProbabilityMeasure P] in
lemma info_meas (n : ℕ) : Measurable (C.info P n) :=
  (C.mass_meas P n).log.neg.div_const _

lemma mass_sum (n : ℕ) (s : Finset ℝ) : ∑ z ∈ s, C.mass P n z ≤ 1 := by
  have hi : Pairwise (Function.onFun Disjoint (fun z => {x | C.read n x = z})) := by
    intro z w h
    exact Set.disjoint_left.mpr (fun x hz hw => h (Eq.trans (Eq.symm hz) hw))
  unfold mass
  rw [← measureReal_biUnion_finset (hi.set_pairwise _) (fun z _ => C.event_meas n z)]
  exact measureReal_le_one

lemma common_size (b : ℝ) (n : ℕ) : ((C.common P b n).card:ℝ) ≤ exp (b*n) := by
  have hh := (sum_le_sum (s := C.common P b n) (f := fun _ => exp (-(b*n)))
    (g := C.mass P n) (fun _ h => (mem_filter.mp h).2)).trans (C.mass_sum P n _)
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hh
  exact hh

lemma mass_positive (n : ℕ) : ∀ᵐ x ∂P, 0 < C.mass P n (C.read n x) := by
  have he : ∀ᵐ x ∂P, ∀ z ∈ C.pool n, C.read n x = z → 0 < C.mass P n z := by
    refine (ae_ball_iff (C.pool n).countable_toSet).mpr fun z _ => ?_
    by_cases h : 0 < C.mass P n z
    · exact ae_of_all _ fun _ _ => h
    have hz : P {x | C.read n x = z} = 0 :=
      not_ne_iff.mp (fun h' => h (ENNReal.toReal_pos h' (measure_ne_top _ _)))
    filter_upwards [ae_iff.mpr (show P {x | ¬ C.read n x ≠ z} = 0 by simpa using hz)] with x hx
    exact fun h' => (hx h').elim
  filter_upwards [he] with x hx
  exact hx _ (C.mem n x) rfl

lemma info_nn (n : ℕ) (x : Ω) : 0 ≤ C.info P n x :=
  div_nonneg (neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)) (by positivity)

omit [IsProbabilityMeasure P] in
lemma common_iff {n : ℕ} (hn : 0 < n) (x : Ω) (hp : 0 < C.mass P n (C.read n x)) :
    C.read n x ∈ C.common P b n ↔ C.info P n x ≤ b := by
  rw [common,mem_filter,and_iff_right (C.mem n x),← log_le_log_iff (exp_pos _) hp,
    log_exp,info,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  constructor <;> intro hh <;> linarith

end Code
end
end Astra.Stationary
