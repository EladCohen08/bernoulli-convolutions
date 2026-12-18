import Renyi.MMean

/-! # Entropy and finite tables with arbitrary dependencies -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω X Y : Type} [MeasurableSpace Ω]

structure Table (Ω X : Type) [MeasurableSpace Ω] where
  pool : Finset X
  read : Ω → X
  mem : ∀ x, read x ∈ pool
  event : ∀ z, MeasurableSet {x | read x = z}

namespace Table
variable (A : Table Ω X) (P : Measure Ω) [IsProbabilityMeasure P]

def mass (z : X) := P.real {x | A.read x = z}

def surprise (x : Ω) := -log (A.mass P (A.read x))

def H := ∫ x, A.surprise P x ∂P

lemma expansion (f : X → ℝ) :
    (fun x => f (A.read x)) =
      fun x => ∑ z ∈ A.pool, {y | A.read y = z}.indicator (fun _ => f z) x := by
  funext x
  rw [sum_eq_single_of_mem _ (A.mem x)]
  · exact (Set.indicator_of_mem (show x ∈ {y | A.read y = A.read x} from rfl)
      (fun _ => f (A.read x))).symm
  exact fun z _ hz => Set.indicator_of_notMem (show x ∉ {y | A.read y = z} from Ne.symm hz) _

lemma integrable (f : X → ℝ) : Integrable (fun x => f (A.read x)) P := by
  rw [A.expansion f]
  exact integrable_finsetSum _ (fun z _ => (integrable_const _).indicator (A.event z))

lemma expected (f : X → ℝ) :
    (∫ x, f (A.read x) ∂P) = ∑ z ∈ A.pool, A.mass P z * f z := by
  rw [A.expansion f,integral_finsetSum]
  · apply sum_congr rfl
    intro z _
    rw [integral_indicator_const _ (A.event z),smul_eq_mul]
    rfl
  exact fun z _ => (integrable_const _).indicator (A.event z)

lemma total : ∑ z ∈ A.pool, A.mass P z = 1 := by
  simpa using (A.expected P (fun _ => 1)).symm

lemma positive : ∀ᵐ x ∂P, 0 < A.mass P (A.read x) := by
  suffices ∀ᵐ x ∂P, ∀ z ∈ A.pool, A.read x = z → 0 < A.mass P z from
    this.mono fun x hx => hx _ (A.mem x) rfl
  refine (ae_ball_iff A.pool.countable_toSet).mpr ?_
  intro z _
  by_cases h : 0 < A.mass P z
  · exact ae_of_all P fun _ _ => h
  have hz : P {x | A.read x = z} = 0 :=
    not_ne_iff.mp (fun h' => h (ENNReal.toReal_pos h' (measure_ne_top _ _)))
  filter_upwards [ae_iff.mpr (show P {x | ¬ A.read x ≠ z} = 0 by simpa using hz)] with x hx
  exact fun h' => (hx h').elim

lemma integrable_surprise : Integrable (A.surprise P) P :=
  A.integrable P (fun z => -log (A.mass P z))

lemma gibbs {w : X → ℝ} (hw : ∀ z ∈ A.pool, 0 ≤ w z)
    (hs : ∑ z ∈ A.pool, w z ≤ 1) (hp : ∀ᵐ x ∂P, 0 < w (A.read x)) :
    A.H P ≤ ∫ x, -log (w (A.read x)) ∂P := by
  let f (z : X) := w z / A.mass P z
  have hi := A.integrable P f
  have hb : (∫ x, f (A.read x) ∂P) ≤ 1 := by
    rw [A.expected P f]
    refine le_trans (sum_le_sum ?_) hs
    intro z hz
    by_cases h : A.mass P z = 0
    · rw [h,zero_mul]; exact hw z hz
    unfold f
    rw [mul_div_cancel₀ _ h]
  have ht : (∫ x, A.surprise P x - -log (w (A.read x)) ∂P) ≤
      ∫ x, f (A.read x) - 1 ∂P := by
    refine integral_mono_ae ((A.integrable_surprise P).sub
      (A.integrable P (fun z => -log (w z)))) (hi.sub (integrable_const _)) ?_
    filter_upwards [A.positive P,hp] with x hx hy
    have h := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h
    change -log (A.mass P (A.read x)) - -log (w (A.read x)) ≤ w (A.read x)/A.mass P (A.read x)-1
    linarith
  rw [integral_sub (A.integrable_surprise P) (A.integrable P (fun z => -log (w z))),
    integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at ht
  exact sub_nonpos.mp (ht.trans (sub_nonpos.mpr hb))

end Table
end
end Astra.Stationary
