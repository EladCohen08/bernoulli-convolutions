import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A logarithmic variance inequality for posterior probabilities

Section 2 of the entropy windows manuscript. The potential is finite at
zero. Zero-mass parent cells are allowed when their children also vanish.
-/
namespace Astra.Information
open Real Finset
noncomputable section

def potential (x : ℝ) := x * (2 - log x) ^ 2

def slope (x : ℝ) := (2 - log x) ^ 2 - 2 * (2 - log x)

private theorem upper_ratio {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v - 2 + (2 + v) * exp (-v) := by
  let g := fun x : ℝ => x - 2 + (2 + x) * exp (-x)
  have hd (x : ℝ) : HasDerivAt g (1 - (x + 1) * exp (-x)) x := by
    have h := hasDerivAt_id' x
    convert (h.sub_const 2).add ((h.const_add 2).mul h.neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (by unfold g; fun_prop)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x _
    rw [sub_nonneg, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos x)]
    exact add_one_le_exp x
  simpa [g] using mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv

private theorem ratio_bound {d v : ℝ} (h : 2 ≤ d) (h' : 2 + v ≤ d) :
    v ^ 2 ≤ d * (v - 1 + exp (-v)) := by
  have hn : 0 ≤ v - 1 + exp (-v) := by linarith [add_one_le_exp (-v)]
  rcases le_total v 0 with hv | hv
  · exact le_trans (by linarith [quadratic_le_exp_of_nonneg (neg_nonneg.mpr hv)])
      (mul_le_mul_of_nonneg_right h hn)
  · exact le_trans (by nlinarith [upper_ratio hv]) (mul_le_mul_of_nonneg_right h' hn)

theorem log_ratio_le {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : x = 0 → y = 0) :
    y * log (y / x) ^ 2 ≤ potential x + slope x * (y - x) - potential y := by
  rcases hy.eq_or_lt with e | hy
  · rw [← e]
    simp [potential, slope]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx hx')]
  have hxp := hx.lt_of_ne (fun h => hy.ne' (hz h.symm))
  have h := ratio_bound (d := 2 - log x) (v := log (y/x))
    (by linarith [log_nonpos hx hx'])
    (by rw [log_div hy.ne' hxp.ne']; linarith [log_nonpos hy.le hy'])
  have h1 := mul_le_mul_of_nonneg_left h hy.le
  rw [exp_neg, exp_log (by positivity), inv_div, log_div hy.ne' hxp.ne'] at h1
  field_simp at h1
  unfold potential slope
  rw [log_div hy.ne' hxp.ne']
  linarith only [h1]

/-- One conditional distribution of the refined posterior has mean x.
After averaging, the linear terms cancel exactly. -/
theorem refinement {ι : Type*} (s : Finset ι) (p y : ι → ℝ) (x : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ i ∈ s, p i * y i = x) :
    (∑ i ∈ s, p i * (y i * log (y i / x) ^ 2)) ≤
      potential x - ∑ i ∈ s, p i * potential (y i) := by
  have hx : 0 ≤ x := hm ▸ sum_nonneg fun i hi => mul_nonneg (hp i hi) (hy i hi).1
  have hx' : x ≤ 1 := by
    rw [← hm, ← hs]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (hp i hi) (hy i hi).2
  have point (i : ι) (hi : i ∈ s) :
      p i * (y i * log (y i / x) ^ 2) ≤
        p i * (potential x + slope x * (y i - x) - potential (y i)) := by
    rcases (hp i hi).eq_or_lt with e | h
    · simp [← e]
    apply mul_le_mul_of_nonneg_left _ h.le
    refine log_ratio_le hx hx' (hy i hi).1 (hy i hi).2 fun he => ?_
    have he' := single_le_sum (f := fun j => p j * y j)
      (fun j hj => mul_nonneg (hp j hj) (hy j hj).1) hi
    rw [hm, he] at he'
    exact le_antisymm (nonpos_of_mul_nonpos_right he' h) (hy i hi).1
  refine (sum_le_sum point).trans ?_
  simp_rw [show ∀ i, p i * (potential x + slope x * (y i - x) - potential (y i)) =
    p i * potential x + slope x * (p i * y i - p i * x) - p i * potential (y i) by intro i; ring]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    ← sum_mul, hm, hs]
  simp

/-- An alphabet of size A has total potential at most (2 + log A)².
Use the tangent at the uniform distribution, even for a biased letter. -/
theorem potential_sum {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, p i = 1) :
    ∑ i, potential (p i) ≤ (2 + log (Fintype.card α)) ^ 2 := by
  let A := (Fintype.card α : ℝ)
  have hA : 1 ≤ A := by unfold A; exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos)
  have ha : 0 < A := by linarith
  have aux (i : α) : potential (p i) ≤ potential A⁻¹ + slope A⁻¹ * (p i - A⁻¹) := by
    have h := log_ratio_le (inv_pos.mpr ha).le (inv_le_one_of_one_le₀ hA) (hp i).1 (hp i).2
      (fun e => ((inv_pos.mpr ha).ne' e).elim)
    linarith only [h, mul_nonneg (hp i).1 (sq_nonneg (log (p i / A⁻¹)))]
  refine (sum_le_sum (s := univ) (fun i _ => aux i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hs, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  change A * potential A⁻¹ + slope A⁻¹ * (1 - A * A⁻¹) ≤ (2 + log A) ^ 2
  simp only [potential, log_inv, sub_neg_eq_add, ← mul_assoc, mul_inv_cancel₀ ha.ne']
  simp

/-- A finite martingale of posterior probabilities. The test-function
identity is the tower property and allows arbitrary selected times. -/
theorem posterior_budget {Ω α : Type*} [Fintype Ω] [Fintype α] [Nonempty α]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (p : ℕ → Ω → α → ℝ) (hp : ∀ j ω a, p j ω a ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ j ω, ∑ a, p j ω a = 1)
    (tower : ∀ j a (f : ℝ → ℝ),
      ∑ ω, w ω * f (p j ω a) * (p (j+1) ω a - p j ω a) = 0)
    (n : ℕ) :
    ∑ j ∈ range n, ∑ a, ∑ ω, w ω * (p (j+1) ω a *
      log (p (j+1) ω a / p j ω a) ^ 2) ≤ (2 + log (Fintype.card α)) ^ 2 := by
  let V := fun j a => ∑ ω, w ω * potential (p j ω a)
  have step (j : ℕ) (a : α) :
      ∑ ω, w ω * (p (j+1) ω a * log (p (j+1) ω a / p j ω a) ^ 2) ≤
        V j a - V (j+1) a := by
    have vanish (ω : Ω) (hw' : 0 < w ω) (hz : p j ω a = 0) : p (j+1) ω a = 0 := by
      let f := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
      have hpos (b : Ω) (_ : b ∈ univ) :
          0 ≤ w b * f (p j b a) * (p (j+1) b a - p j b a) := by
        by_cases h : p j b a = 0
        · simpa [h, f] using mul_nonneg (hw b) (hp (j+1) b a).1
        simp [f, h]
      have h := (single_le_sum hpos (mem_univ ω)).trans_eq (tower j a f)
      simp [hz, f] at h
      exact le_antisymm (nonpos_of_mul_nonpos_right h hw') (hp _ _ _).1
    unfold V
    rw [← add_zero (∑ ω, w ω * potential (p j ω a)), ← tower j a slope,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    rcases (hw ω).eq_or_lt with e | e
    · simp [← e]
    have h := mul_le_mul_of_nonneg_left (log_ratio_le (hp j ω a).1 (hp j ω a).2
      (hp (j+1) ω a).1 (hp (j+1) ω a).2 (vanish ω e)) e.le
    linarith only [h]
  refine (sum_le_sum (fun j _ => sum_le_sum (fun a _ => step j a))).trans ?_
  simp_rw [sum_sub_distrib]
  rw [← sum_sub_distrib, sum_range_sub' (fun j => ∑ a, V j a)]
  have hpos : 0 ≤ ∑ a, V n a := by
    exact sum_nonneg fun a _ => sum_nonneg fun ω _ =>
      mul_nonneg (hw ω) (mul_nonneg (hp n ω a).1 (sq_nonneg _))
  apply (sub_le_self _ hpos).trans
  unfold V
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (potential_sum (p 0 ω) (hp 0 ω) (hs 0 ω)) (hw ω)
  rwa [← sum_mul, hw1, one_mul] at h

end
end Astra.Information
#print axioms Astra.Information.log_ratio_le
#print axioms Astra.Information.refinement
#print axioms Astra.Information.posterior_budget
