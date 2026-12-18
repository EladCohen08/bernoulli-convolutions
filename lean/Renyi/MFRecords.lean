import Renyi.MFPacking

/-! # Mass records control both signs of the moment exponent -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable (μ : Measure ℝ) (x a : ℝ)

def score (n : ℕ) := μ.real (closedBall x (mesh n)) * exp (a*n)

def heavy : Set ℝ := {y | ¬BddAbove (Set.range (score μ y a))}

/-- Compare two radii, leaving room to move the center. -/
def record (n : ℕ) : Set ℝ :=
  {y | 1 ≤ score μ y a (n+2) ∧ score μ y a n ≤ score μ y a (n+2)}

lemma record_often (h : x ∈ heavy μ a) (N : ℕ) : ∃ n ≥ N, x ∈ record μ a n := by
  let f := score μ x a
  obtain ⟨k,_,hk⟩ := exists_max_image (range (N+2)) f ⟨0,by simp⟩
  have he : ∃ m : ℕ, max 1 (f k) < f m := by
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := not_bddAbove_iff.mp h (max 1 (f k))
    exact ⟨m,hm⟩
  have hm := Nat.find_spec he
  have hN : N+2 ≤ Nat.find he := le_of_not_gt fun hn =>
    hm.not_ge ((hk _ (mem_range.mpr hn)).trans (le_max_right _ _))
  have hs := le_of_not_gt (Nat.find_min he (show Nat.find he - 2 < Nat.find he by omega))
  refine ⟨Nat.find he - 2,by omega,?_⟩
  unfold record
  simp only [Set.mem_ofPred_eq, Nat.sub_add_cancel (show 2 ≤ Nat.find he by omega)]
  exact ⟨(le_max_left _ _).trans hm.le, hs.trans hm.le⟩

lemma double_mesh (n : ℕ) : 2 * mesh (n+1) ≤ mesh n := by
  simp only [mesh,Nat.cast_add,Nat.cast_one,neg_add,exp_add,exp_neg (1:ℝ)]
  rw [← mul_assoc,mul_comm (2:ℝ), mul_assoc]
  exact mul_le_of_le_one_right (exp_pos _).le
    (by rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp 1])

variable {μ x a} [IsProbabilityMeasure μ] {n : ℕ} {q : ℝ}

omit [IsProbabilityMeasure μ] in
lemma record_bounds (h : x ∈ record μ a n) :
    exp (-a*(n+2 : ℝ)) ≤ μ.real (closedBall x (mesh (n+2))) ∧
    μ.real (closedBall x (mesh n)) ≤ μ.real (closedBall x (mesh (n+2))) * exp (2*a) := by
  have h₁ := h.1
  have h₂ := h.2
  simp only [score,Nat.cast_add,Nat.cast_ofNat] at h₁ h₂
  constructor
  · rw [neg_mul,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    exact h₁
  rw [← mul_le_mul_iff_left₀ (exp_pos (a*n)),mul_assoc,← exp_add,
    show 2*a+a*n = a*(n+2) by ring]
  exact h₂

lemma mass_compare (x : ℝ) {y : ℝ} (hy : y ∈ closedBall x (mesh (n+2))) :
    μ.real (closedBall x (mesh (n+2))) ≤ μ.real (closedBall y (mesh (n+1))) ∧
    μ.real (closedBall y (mesh (n+1))) ≤ μ.real (closedBall x (mesh n)) := by
  have hu := mem_closedBall.mp hy
  constructor
  · refine measureReal_mono ?_
    intro z hz
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hz,dist_triangle_right z y x,double_mesh (n+1)]
  refine measureReal_mono ?_
  intro z hz
  rw [mem_closedBall]
  linarith [mem_closedBall.mp hz,dist_triangle z y x,mesh_anti (show n+1 ≤ n+2 by omega),double_mesh n]

def cost (a q : ℝ) := 2*a*q - min 0 (2*a*(q-1))

lemma record_numerical (hq : 0 ≤ q) {m y : ℝ}
    (hm : exp (-a*(n+2 : ℝ)) ≤ m) (hl : m ≤ y) (hu : y ≤ m * exp (2*a)) :
    exp (-a*q*n - cost a q) / m ≤ y ^ (q-1) := by
  have hp := (exp_pos _).trans_le hm
  have hy := hp.trans_le hl
  rw [rpow_def_of_pos hy,← exp_log hp,← exp_sub,exp_le_exp]
  have h₀ := log_le_log (exp_pos _) hm
  have h₁ := log_le_log hp hl
  have h₂ := log_le_log hy hu
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at h₂
  rw [log_exp] at h₀
  unfold cost
  rcases le_total 1 q with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right h₀ hq, min_le_left 0 (2*a*(q-1)),
      mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]
  nlinarith only [mul_le_mul_of_nonneg_right h₀ hq, min_le_right 0 (2*a*(q-1)),
    mul_le_mul_of_nonpos_right h₂ (sub_nonpos.mpr h)]

end
end Astra.Multifractal
