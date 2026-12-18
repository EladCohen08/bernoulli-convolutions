import Renyi.MFSlow

/-! # A Cantor family of points with prescribed prefixes -/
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

abbrev Path := (i : ℕ) → ↥(C.S i)

def front (k : ℕ) (ω : C.Path) := ∑ i ∈ range k, l^C.start i * (ω i:ℝ)

def point (ω : C.Path) := ∑' i, l^C.start i * (ω i:ℝ)

lemma measurable_point : Measurable C.point := by
  refine Measurable.tsum fun i => measurable_const.mul ?_
  exact measurable_subtype_coe.comp (measurable_pi_apply i)

lemma front_step (k : ℕ) (ω : C.Path) :
    C.front (k+1) ω = C.front k ω + l^C.start k * (ω k:ℝ) :=
  sum_range_succ _ _

lemma segment (hl : 0 < l) (hu : l < 1) (k : ℕ) (ω : C.Path) :
    0 ≤ l^C.start k * (ω k:ℝ) ∧
    l^C.start k * (ω k:ℝ) ≤ radius l (C.start k) - radius l (C.start (k+1)) := by
  obtain ⟨x,hx,_⟩ := (C.family k).atom _ (ω k).property
  have he : 0 ≤ val A (C.len k) l x :=
    sum_nonneg fun _ _ => mul_nonneg (pow_pos hl _).le (A.lo _)
  have he' : val A (C.len k) l x ≤ ∑ i ∈ range (C.len k), l^i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun _ _ => mul_le_of_le_one_right (pow_pos hl _).le (A.hi _)
  rw [← hx,C.step]
  refine ⟨mul_nonneg (pow_pos hl _).le he,
    (mul_le_mul_of_nonneg_left he' (pow_pos hl _).le).trans_eq ?_⟩
  rw [geom_sum_eq (ne_of_lt hu),radius,radius,pow_add]
  have h1 := sub_pos.mpr hu
  rw [show l-1 = -(1-l) by ring,div_neg]
  field_simp
  ring

lemma front_bounds (hl : 0 < l) (hu : l < 1) (k n : ℕ) (h : k ≤ n) (ω : C.Path) :
    C.front k ω ≤ C.front n ω ∧
    C.front n ω + radius l (C.start n) ≤ C.front k ω + radius l (C.start k) := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n _ ih =>
    obtain ⟨h1,h2⟩ := C.segment hl hu n ω
    rw [C.front_step]
    constructor <;> linarith [ih.1,ih.2]

lemma front_limit (hl : 0 < l) (hu : l < 1) (ω : C.Path) :
    Tendsto (fun k => C.front k ω) atTop (𝓝 (C.point ω)) := by
  have hs := summable_of_sum_range_le
    (f := fun i => l^C.start i * (ω i:ℝ)) (c := C.front 0 ω + radius l (C.start 0))
    (fun i => (C.segment hl hu i ω).1)
    (fun n => (le_add_of_nonneg_right (radius_pos hl hu (C.start n)).le).trans
      (C.front_bounds hl hu 0 n (Nat.zero_le n) ω).2)
  exact hs.hasSum.tendsto_sum_nat

lemma distance (hl : 0 < l) (hu : l < 1) (k : ℕ) (ω : C.Path) :
    dist (C.point ω) (C.front k ω) ≤ radius l (C.start k) := by
  apply le_of_tendsto ((C.front_limit hl hu ω).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨h1,h2⟩ := C.front_bounds hl hu k n hn ω
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith [radius_pos hl hu (C.start n)]

end Scheme

end
end Astra.Multifractal
