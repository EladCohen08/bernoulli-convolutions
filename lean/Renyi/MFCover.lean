import Mathlib.Topology.MetricSpace.HausdorffDimension
import Renyi.FullSpectrum

/-! # Counting covers at exponential scales and Hausdorff dimension -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

/-- A fixed mesh, independent of the contraction. -/
def mesh (n : ℕ) : ℝ := exp (-(n:ℝ))

lemma mesh_pos (n : ℕ) : 0 < mesh n := exp_pos _
lemma mesh_anti : Antitone mesh := by
  intro i j h
  exact exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h))

lemma mesh_limit : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Eventually.of_forall mesh_pos⟩

lemma mesh_diam (n : ℕ) (x : ℝ) :
    ediam (closedBall x (2 * mesh n)) ≤ ENNReal.ofReal (4 * mesh n) := by
  refine Metric.ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [dist_triangle_right y z x, mem_closedBall.mp hy, mem_closedBall.mp hz])

lemma mesh_energy {t : ℝ} (d : ℝ≥0) {n : ℕ} (S : Finset ℝ)
    (hc : (S.card:ℝ) ≤ exp (t*n)) :
    (∑' x : (S), ediam (closedBall (x:ℝ) (2 * mesh n)) ^ (d:ℝ)) ≤
      ENNReal.ofReal ((4:ℝ) ^ (d:ℝ)) * ENNReal.ofReal (exp (t-d)) ^ n := by
  have hn := mesh_pos n
  rw [tsum_fintype]
  apply (sum_le_card_nsmul (univ : Finset (S))
    (fun i => ediam (closedBall (i:ℝ) (2 * mesh n)) ^ (d:ℝ)) _ (fun i _ =>
    ENNReal.rpow_le_rpow (mesh_diam n (i:ℝ)) d.coe_nonneg)).trans
  simp only [nsmul_eq_mul,card_univ,Fintype.card_coe]
  rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_nonneg (by positivity) d.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (4 * mesh n) ^ (d:ℝ))).trans
  rw [Real.mul_rpow (by norm_num) hn.le, mesh, ← Real.exp_mul, ← Real.exp_nat_mul]
  rw [mul_left_comm,← Real.exp_add, show t * n + -(n:ℝ) * d = n * (t-d) by ring]

lemma dim_cover {s : Set ℝ} {t : ℝ} (S : ℕ → Finset ℝ)
    (hc : ∀ᶠ n in atTop, ((S n).card:ℝ) ≤ exp (t*n))
    (hs : ∀ x ∈ s, ∀ N : ℕ, ∃ n ≥ N, ∃ y ∈ S n, x ∈ closedBall y (2 * mesh n)) :
    dimH s ≤ ENNReal.ofReal t := by
  apply dimH_le
  intro d hd
  by_contra! hh
  have ht : t < d := by
    by_contra! h
    exact hh.not_ge (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h)
  let R := ENNReal.ofReal (exp (t-d))
  let C := ENNReal.ofReal ((4:ℝ) ^ (d:ℝ))
  let I (n : ℕ) := Σ j : ℕ, ↥(S (n+j))
  let T (n : ℕ) (i : I n) := closedBall (i.2:ℝ) (2 * mesh (n+i.1))
  have hR : R < 1 := ENNReal.ofReal_lt_one.mpr (exp_lt_one_iff.mpr (by linarith))
  have hr : Tendsto (fun n => ENNReal.ofReal (4 * mesh n)) atTop (𝓝 0) := by
    have hu := (tendsto_nhdsWithin_iff.mp mesh_limit).1
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (hu.const_mul 4)
  have ht' (n) (i : I n) : ediam (T n i) ≤ ENNReal.ofReal (4 * mesh n) :=
    (mesh_diam _ _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mesh_anti (Nat.le_add_right n _)) (by norm_num)))
  have hs' (n) : s ⊆ ⋃ i, T n i := by
    intro x hx
    obtain ⟨m,hm,y,hy,hyx⟩ := hs x hx n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact Set.mem_iUnion.mpr ⟨⟨j,⟨y,hy⟩⟩,hyx⟩
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (d:ℝ) s _ hr T
    (Eventually.of_forall ht') (Eventually.of_forall hs')
  rw [hd] at hμ
  apply (not_le.mpr (show C * (1-R)⁻¹ < ⊤ from ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hR))))
  apply hμ.trans
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  apply (tsum_sigma (fun j (x : ↥(S (n+j))) =>
    ediam (closedBall (x:ℝ) (2 * mesh (n+j))) ^ (d:ℝ))).trans_le
  apply tsum_le_tsum
  intro j
  exact (mesh_energy d _ (hN _ (hn.trans (Nat.le_add_right n j)))).trans
    (by
      change C * R ^ (n+j) ≤ C * R ^ j
      rw [pow_add]
      exact mul_le_mul_right (mul_le_of_le_one_left' (pow_le_one₀ (by positivity) hR.le)) _)

end
end Astra.Multifractal
