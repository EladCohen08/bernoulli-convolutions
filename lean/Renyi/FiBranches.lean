import Renyi.FiRank

/-! # Which distinct prefix sums have an infinite continuation? -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

/-- All full series values reachable from a single prefix value. -/
def branch (K : Set ℝ) (u v : ℝ) : Set ℝ := (fun y => v+u*y) '' K

/-- Keep precisely the candidate positions that can continue to x. -/
def compatible (S : Finset ℝ) (K : Set ℝ) (u x : ℝ) :=
  S.filter (fun v => x ∈ branch K u v)

variable {S : Finset ℝ} {K' : Set ℝ}

lemma mem_compatible :
    v ∈ compatible S K' u x ↔ v ∈ S ∧ ∃ y ∈ K', v+u*y = x := mem_filter

lemma branch_compact (h : IsCompact K') (u v : ℝ) : IsCompact (branch K' u v) :=
  h.image (by fun_prop)

lemma branch_volume (h : u ≠ 0) (v : ℝ) (S : Set ℝ) :
    volume.real (branch S u v) = |u| * volume.real S := by
  have hi : Function.Injective (fun y => v+u*y) :=
    fun _ _ he => mul_left_cancel₀ h (add_left_cancel he)
  have he := volume_inverse h v (branch S u v)
  unfold branch at he
  rw [Set.preimage_image_eq _ hi] at he
  rw [measureReal_def,measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr h),one_mul]
  rfl

lemma compatible_meas (S : Finset ℝ) (h : IsCompact K') (u : ℝ) :
    Measurable (fun x => ((compatible S K' u x).card : ℝ)) := by
  have he : (fun x => ((compatible S K' u x).card : ℝ)) =
      fun x => ∑ v ∈ S, (branch K' u v).indicator (1 : ℝ → ℝ) x :=
    funext fun x => (sum_count S (branch K' u) x).symm
  rw [he]
  exact Finset.measurable_sum _ (fun v _ =>
    measurable_const.indicator (branch_compact h u v).measurableSet)

lemma compact_support (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) :
    IsCompact (law A l).support := (coding A hl hu).symm ▸ image_compact A hu

lemma reaches (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (n : ℕ) (ω : ℕ → α) :
    Many.series A l ω ∈ branch (law A l).support (l^n) (read A l n ω) := by
  rw [coding A hl hu]
  exact ⟨_,Set.mem_range_self (fun i => ω (i+n)),(split_series A hu n ω).symm⟩

end
end Astra.Fibres
