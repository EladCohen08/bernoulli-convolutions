import Renyi.RVGeometry

/-! # Cylinder maps and the support interval -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (series first)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma split_series (A : Alphabet α) (hu : |l| < 1) (n : ℕ) (ω : ℕ → α) :
    series A l ω = val A n l (first n ω) + l^n * series A l (fun i => ω (i+n)) := by
  rw [first_val,Many.partialSum,Many.series,← (signed_sum A hu ω).sum_add_tsum_nat_add n,Many.series,
    ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [pow_add,mul_comm (l^i),mul_assoc]

lemma insert_word (hl : l ≠ 0) (hu : |l| < 1) (u : Word α n)
    {x : ℝ} (hx : x ∈ (law A l).support) :
    val A n l u + l^n*x ∈ (law A l).support := by
  rw [coding A hl hu] at hx ⊢
  obtain ⟨ω,rfl⟩ := hx
  let ξ := fun i : ℕ => if h : i < n then u ⟨i,h⟩ else ω (i-n)
  have he : first n ξ = u := by funext i; simp [ξ,first]
  refine ⟨ξ,?_⟩
  rw [split_series A hu n ξ,he]
  simp [ξ]

lemma prefix_support (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (u : Word α n) : val A n l u ∈ (law A l).support := by
  have hz : 0 ∈ (law A l).support := by
    rw [coding A hl hu]
    exact ⟨fun _ => A.left,by simp [Many.series,A.zero]⟩
  simpa using insert_word hl hu u hz

lemma interval_support (A : Alphabet α) (hl : 1/2 < l) (hu : l < 1) :
    Set.Ioo 0 (1/(1-l)) ⊆ (law A l).support := by
  have hp : 0 < l := by linarith
  intro x hx
  choose u y hy he using fun n => Many.coding A hl hu rfl n hx
  have hlim : Tendsto (fun n => val A n l (u n)) atTop (𝓝 x) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu).mul_const (1/(1-l))
    rw [zero_mul] at ht
    have hz := squeeze_zero (fun n => mul_nonneg (pow_nonneg hp.le n) (hy n).1.le)
      (fun n => mul_le_mul_of_nonneg_left (hy n).2.le (pow_nonneg hp.le n)) ht
    have H := tendsto_const_nhds (x := x) |>.sub hz
    rw [sub_zero] at H
    refine H.congr' (Eventually.of_forall fun n => ?_)
    exact sub_eq_of_eq_add (he n)
  exact Measure.isClosed_support.mem_of_tendsto hlim
    (Eventually.of_forall fun n => prefix_support A hp.ne' (by rwa [abs_of_pos hp]) (u n))

end
end Astra.Scenery
