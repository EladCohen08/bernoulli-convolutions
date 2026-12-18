import Renyi.OYoung

/-! # A flat random translate improves every finite Rényi order -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {q a b t p : ℝ}

lemma hist_unit (P : Law Ω) (Y : Ω → ℤ) (s : Finset ℤ) :
    ∑ i ∈ s, hist P Y i ≤ 1 := by
  have h := en_budget P Y (show (0:ℝ) < 1 by norm_num) s
  simpa only [en,rpow_one,hist_one] using h

lemma aff_one (hq : 1 < q) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : b ≤ p) :
    √(a^q)*√b ≤ √(t^(q-1))* (√a*√b) + √(p/t)* (√(a^q)*√a) := by
  rcases le_total a t with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [power_step ha hq,sqrt_mul ha,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (rpow_le_rpow ha h (by linarith : 0 ≤ q-1))) (sqrt_nonneg _)) (sqrt_nonneg _)
  have hp0 : 0 ≤ p := hb.trans hp
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_left_comm (√(p/t)),← sqrt_mul (by positivity : 0 ≤ p/t)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hp.trans ?_)) (sqrt_nonneg _)
  exact (div_mul_cancel₀ p ht.ne').ge.trans (mul_le_mul_of_nonneg_left h (by positivity))

lemma aff_total (P : Law Ω) (X : Ω → ℤ) (Q : Law Γ) (Y : Γ → ℤ)
    (hq : 1 < q) (ht : 0 < t) (hp : ∀ i, hist Q Y i ≤ p) :
    affinity (univ.image X) (fun i => hist P X i ^ q) (hist Q Y) ≤
      √(t^(q-1)) + √(p/t)*√(en P X q) := by
  have hX := hist_unit P X (univ.image X)
  have h1 := affinity_le (hist_nn P X) (hist_nn Q Y) hX (hist_unit Q Y (univ.image X))
  have h2 := affinity_le (fun i => Real.rpow_nonneg (hist_nn P X i) q)
    (hist_nn P X) (en_budget P X (by linarith : 0 < q) (univ.image X)) hX
  rw [sqrt_one,mul_one] at h1 h2
  unfold affinity at *
  refine (sum_le_sum fun i _ => aff_one hq ht (hist_nn _ _ _) (hist_nn _ _ _) (hp i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_of_le_one_right (sqrt_nonneg _) h1)
    (mul_le_mul_of_nonneg_left h2 (sqrt_nonneg _))

def radicand (P : Law Ω) (X : Ω → ℤ) (q : ℝ) (i : ℤ) := √(hist P X i ^ q)

lemma rad_sq (P : Law Ω) (X : Ω → ℤ) (q : ℝ) (i : ℤ) :
    radicand P X q i ^ 2 = hist P X i ^ q := sq_sqrt (Real.rpow_nonneg (hist_nn ..) _)

lemma rad_window (P : Law Ω) (X : Ω → ℤ) (hq : 1 < q) :
    Window (radicand P X q) (univ.image X) (en P X q) := by
  refine ⟨fun _ => sqrt_nonneg _,fun i hi => ?_,?_⟩
  · have hz : hist P X i = 0 := (P.cong (f := fun y => flag (X y = i)) (g := fun _ => 0)
      (fun y => flag_false fun e => hi (mem_image.mpr ⟨y,mem_univ _,e⟩))).trans (P.const _)
    rw [radicand,hz,Real.zero_rpow (by linarith : q ≠ 0),sqrt_zero]
  simp_rw [rad_sq]
  unfold en
  congr 2
  exact Subsingleton.elim ..

end
end Astra.Resolution
