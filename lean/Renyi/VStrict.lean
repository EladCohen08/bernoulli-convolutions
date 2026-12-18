import Renyi.VTriple

/-! # Keeping the strict pressure gap after smoothing -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter Topology
namespace Path

lemma strict_cost (x : ℝ) : ∑ i : Letter, |c i x| * costOne (step i x) < 4 := by
  have h (i : Letter) := mul_le_mul_of_nonneg_left (one_le_two (step i x)) (abs_nonneg (c i x))
  by_contra! hc
  have he : (∑ i : Letter, |c i x| * costOne (step i x)) = ∑ i : Letter, |c i x| * 2 := by
    apply le_antisymm (sum_le_sum fun i _ => h i)
    rw [← sum_mul]
    exact (show costOne x*2 ≤ 4 by linarith [one_le_two x]).trans hc
  have hh := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i)).mp he
  have ht (i : Letter) : |c i x| = c i x ^ 2 := by
    by_cases hi : c i x = 0
    · simp [hi]
    have hr := mul_left_cancel₀ (abs_ne_zero.mpr hi) (hh i (mem_univ i))
    have hu : c i x ^ 2 = 0 ∨ c i x ^ 2 = 1 := one_eq (step i x) hr
    have hx : c i x ^ 2 = 1 := hu.resolve_left (pow_ne_zero 2 hi)
    rw [← sqrt_sq_eq_abs,hx,sqrt_one]
  rw [he,← sum_mul] at hc
  simp_rw [ht] at hc
  linarith [(cosine_data x).2]

def smoothed (u x : ℝ) := √(1-u+u*cos (π*x)^2)
def twice (u z : ℝ) :=
  ∑ i : Letter, smoothed u (step i z) * ∑ j : Letter, smoothed u (step j (step i z))

lemma twice_one (z : ℝ) : twice 1 z < 4 := by
  simp only [twice,smoothed,sub_self,zero_add,one_mul,sqrt_sq_eq_abs]
  exact
    (show ∑ i : Letter, |cos (π*step i z)| * ∑ j : Letter, |cos (π*step j (step i z))| < 4
      from strict_cost z)

lemma twice_cont : Continuous (fun p : ℝ × ℝ => twice p.1 p.2) := by
  unfold twice smoothed step
  fun_prop

private lemma margin (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (h1 : ∀ z, F 1 z < 4) : ∃ u b : ℝ, 0 < u ∧ u < 1 ∧ 0 ≤ b ∧ b < log 2 ∧
    ∀ z ∈ Set.Icc (0:ℝ) 2, F u z ≤ exp (2*b) := by
  have hs : ({1} : Set ℝ) ×ˢ Set.Icc (0:ℝ) 2 ⊆ {p : ℝ × ℝ | F p.1 p.2 < 4} := by
    rintro ⟨u,z⟩ ⟨hu,_⟩
    change u = 1 at hu
    subst u
    exact h1 z
  obtain ⟨U,V,hU,_,hU1,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt hF (continuous_const (y := (4:ℝ)))) hs
  have ht : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ U := mem_nhdsWithin_of_mem_nhds
    (hU.mem_nhds (hU1 (Set.mem_singleton 1)))
  obtain ⟨u,hu,hu0,hu1⟩ := (ht.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds (by norm_num : (0:ℝ) < 1))).and self_mem_nhdsWithin)).exists
  have hw : Continuous (F u) := hF.comp (show Continuous (fun z : ℝ => (u,z)) from continuous_const.prodMk continuous_id)
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (by norm_num : (0:ℝ) ≤ 2)) hw.continuousOn
  have hl : F u z < 4 := hUV (show (u,z) ∈ U ×ˢ V from ⟨hu,hV hz⟩)
  let B := max 1 (F u z)
  have hb : 1 ≤ B := le_max_left ..
  have hb' : B < 4 := max_lt (by norm_num) hl
  have hp : 0 < B := by linarith
  refine ⟨u,log B/2,hu0,hu1,div_nonneg (log_nonneg hb) (by norm_num),?_,?_⟩
  · have he := log_lt_log hp (show B < 2^2 by linarith)
    rw [log_pow] at he
    norm_num at he
    linarith
  intro x hx
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log hp]
  exact (hz' hx).trans (le_max_right ..)

theorem smooth_gap : ∃ u b : ℝ, 0 < u ∧ u < 1 ∧ 0 ≤ b ∧ b < log 2 ∧
    ∀ z ∈ Set.Icc (0:ℝ) 2, twice u z ≤ exp (2*b) :=
  margin twice twice_cont twice_one

end Path

end
end Astra.Dyad
