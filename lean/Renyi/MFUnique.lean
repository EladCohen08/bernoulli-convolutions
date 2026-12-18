import Renyi.MFAtom

/-! # A short interval can meet only one cylinder -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (radius radius_pos)
namespace Scheme

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ} (C : Scheme A l a b)

def scale (k : ℕ) := 2 * radius l (C.start k)

lemma scale_pos (hl : 0 < l) (hu : l < 1) (k : ℕ) : 0 < C.scale k :=
  mul_pos (by norm_num) (radius_pos hl hu _)

lemma scale_limit (hl : 0 < l) (hu : l < 1) : Tendsto C.scale atTop (𝓝 0) := by
  have ht := ((tendsto_nhdsWithin_iff.mp (radius_limit hl hu)).1.comp C.grows.tendsto_atTop)
  simpa only [mul_zero] using! (ht.const_mul 2)

lemma scale_step (hl : 0 < l) (hu : l < 1) (k : ℕ) : C.scale (k+1) ≤ C.scale k := by
  unfold scale radius
  have hp : 0 < 1-l := by linarith
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl.le hu.le
      (C.grows.monotone (Nat.le_succ k))) (by positivity)) (by norm_num)

lemma agree (hl : 0 < l) (hu : l < 1) (k : ℕ) {ω ξ : C.Path}
    (h : dist (C.point ω) (C.point ξ) ≤ 2 * C.scale k) :
    ∀ i < k, ω i = ξ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (h.trans (mul_le_mul_of_nonneg_left (C.scale_step hl hu k) (by norm_num)))
    have hf : C.front k ω = C.front k ξ := by
      unfold front
      exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact he i hi
    by_contra hn
    have hs := (C.family i).separated _ (ω i).property _ (ξ i).property
      (fun hval => hn (Subtype.ext hval))
    have hbig : 8*radius l (C.start (i+1)) < dist (C.front (i+1) ω) (C.front (i+1) ξ) := by
      rw [C.front_step,C.front_step,hf,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,
        abs_mul,abs_of_pos (pow_pos hl _),C.step]
      rw [Real.dist_eq] at hs
      apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hs (pow_pos hl (C.start i)))
      unfold radius
      rw [pow_add]
      ring
    unfold scale at h
    have hx := C.distance hl hu (i+1) ω
    have hy := C.distance hl hu (i+1) ξ
    have hz := dist_triangle (C.front (i+1) ω) (C.point ω) (C.front (i+1) ξ)
    rw [dist_comm (C.front (i+1) ω) (C.point ω)] at hz
    linarith [dist_triangle (C.point ω) (C.point ξ) (C.front (i+1) ξ),
      radius_pos hl hu (C.start (i+1))]

end Scheme

end
end Astra.Multifractal
