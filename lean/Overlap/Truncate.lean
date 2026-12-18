import Overlap.Branch

/-! # Passing to an arbitrary density without a log-integrability assumption -/
open MeasureTheory Filter Topology Real Finset
namespace Astra.Overlap
open Information Density
noncomputable section
variable {p lam : ℝ} (hp : 0 < p) (hu : p < 1)
variable {m : ℕ} {f : ℝ → ℝ}

def trunc (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  min (k+1:ℝ) (f x + (k+1:ℝ)⁻¹)

lemma trunc_bound (hn : ∀ x, 0 ≤ f x) (k : ℕ) (x : ℝ) :
    (k+1:ℝ)⁻¹ ≤ trunc f k x ∧ trunc f k x ≤ k+1 :=
  ⟨le_min ((inv_le_one_of_one_le₀ (by simp : (1:ℝ) ≤ k+1)).trans (by simp))
    (le_add_of_nonneg_left (hn x)), min_le_left ..⟩

lemma trunc_pos (hn : ∀ x, 0 ≤ f x) (k : ℕ) (x : ℝ) : 0 < trunc f k x :=
  lt_of_lt_of_le (by positivity) (trunc_bound hn k x).1

lemma trunc_tendsto (f : ℝ → ℝ) (x : ℝ) : Tendsto (fun k => trunc f k x) atTop (𝓝 (f x)) := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h : Tendsto (fun k : ℕ => f x + (k+1:ℝ)⁻¹) atTop (𝓝 (f x)) := by
    simpa using ht.inv_tendsto_atTop.const_add (f x)
  apply h.congr'
  filter_upwards [h.eventually (gt_mem_nhds (show f x < f x + 1 by linarith)),
    ht.eventually (eventually_ge_atTop (f x + 1))] with k h1 h2
  exact (min_eq_right (h1.le.trans h2)).symm

lemma trunc_log (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (k : ℕ) :
    BM (fun x => log (trunc f k x)) := by
  refine ⟨by unfold trunc; fun_prop, log (k+1), fun x => ?_⟩
  obtain ⟨h1,h2⟩ := trunc_bound hn k x
  rw [norm_eq_abs,abs_le,← log_inv]
  exact ⟨log_le_log (by positivity) h1,log_le_log (trunc_pos hn k x) h2⟩

lemma cost_bounds (hl : 0 < lam) (hn : ∀ x, 0 ≤ f x) (u v : Word m) (x : ℝ) :
    0 ≤ cost hp hu lam u v f x ∧ cost hp hu lam u v f x ≤ ∑ i, test hp hu lam m f x i := by
  have h (i) : 0 ≤ test hp hu lam m f x i :=
    div_nonneg (mul_nonneg (positive ..).le (div_nonneg (hn _) (hn _))) (by positivity)
  exact ⟨sub_nonneg.mpr ((min_le_left ..).trans (single_le_sum (fun i _ => h i) (mem_univ _))),
    sub_le_self _ (le_min (h _) (h _))⟩

lemma trunc_cost (hl : 0 < lam) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (k : ℕ)
    (u v : Word m) : BM (cost hp hu lam u v (trunc f k)) := by
  refine ⟨by unfold cost test trunc; fun_prop,
    ∑ i : Word m, (coin m p hp hu).wt i * ((k+1:ℝ)/(k+1:ℝ)⁻¹) / lam^m,fun x => ?_⟩
  have h := cost_bounds hp hu hl (fun x => (trunc_pos hn k x).le) u v x
  rw [Real.norm_of_nonneg h.1]
  refine h.2.trans (sum_le_sum fun i _ => ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (trunc_bound hn k _).2 (trunc_pos hn k x).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (trunc_bound hn k x).1))
    (positive hp hu m i).le) (by positivity)

lemma weighted_limit (lam : ℝ) (u v : Word m) (x : ℝ) :
    Tendsto (fun k => f x * cost hp hu lam u v (trunc f k) x)
      atTop (𝓝 (f x * cost hp hu lam u v f x)) := by
  by_cases h : f x = 0
  · simp [h]
  have ht (i : Word m) : Tendsto (fun k => test hp hu lam m (trunc f k) x i)
      atTop (𝓝 (test hp hu lam m f x i)) :=
    (((trunc_tendsto f _).div (trunc_tendsto f x) h).const_mul _).div_const _
  exact (((tendsto_finsetSum _ fun i _ => ht i).sub ((ht u).min (ht v))).const_mul _)

lemma trunc_ratio (hn : ∀ x, 0 ≤ f x) (k : ℕ) (x y : ℝ) :
    f x * (trunc f k y / trunc f k x) ≤ f y + (1 + f x) := by
  have hx := hn x
  have hy := hn y
  have hg := trunc_pos hn k x
  have hy' := trunc_pos hn k y
  by_cases h : f x ≤ k+1
  · have h1 : f x ≤ trunc f k x := le_min h (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ trunc f k y / trunc f k x)).trans ?_
    rw [mul_div_cancel₀ _ hg.ne']
    exact (min_le_right ..).trans (add_le_add le_rfl
      ((inv_le_one_of_one_le₀ (by simp)).trans (by linarith)))
  · have he : trunc f k x = k+1 := min_eq_left (by linarith [show 0 < (k+1:ℝ)⁻¹ by positivity])
    have hle : trunc f k y ≤ trunc f k x := he.symm ▸ (trunc_bound hn k y).2
    exact (mul_le_of_le_one_right hx ((div_le_one hg).mpr hle)).trans (by linarith)

lemma weighted_bound (hl : 0 < lam) (hn : ∀ x, 0 ≤ f x) (k : ℕ) (u v : Word m) (x : ℝ) :
    ‖f x * cost hp hu lam u v (trunc f k) x‖ ≤
      (∑ i : Word m, branch hp hu lam f i x) + (1 + f x) / lam^m := by
  have h := cost_bounds hp hu hl (fun x => (trunc_pos hn k x).le) u v x
  rw [Real.norm_of_nonneg (mul_nonneg (hn _) h.1)]
  refine (mul_le_mul_of_nonneg_left h.2 (hn x)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i : Word m, (branch hp hu lam f i x +
        (coin m p hp hu).wt i * (1 + f x) / lam^m) := by
      apply sum_le_sum
      intro i _
      unfold test branch
      rw [← mul_div_assoc,mul_left_comm,← add_div,← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (trunc_ratio hn k x _)
        (positive ..).le) (by positivity)
    _ = _ := by rw [sum_add_distrib, ← sum_div, ← sum_mul, Tensor.Law.mass_one, one_mul]

end
end Astra.Overlap
#print axioms Astra.Overlap.weighted_bound
