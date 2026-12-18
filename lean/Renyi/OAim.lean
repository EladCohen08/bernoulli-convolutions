import Renyi.OSparse

/-! # Counting predictable short steps -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) {R : ℝ}
    {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

def price (R : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  log R * (flag (P.aim R R Y c j x)-1)

lemma aim_cost (hp : P.Full) (hr : 1 ≤ R) (hc : Tiles R Y c) (j : ℕ) (x : Ω) :
    (P.given (c j) x).E (fun y => exp (price P R Y c j y) * (1/P.cell (c (j+1)) y)) ≤
    exp (log 34) * (1/P.cell (c j) x) := by
  let z := P.forecast R Y c j x
  let f := fun i => exp (log R * (flag (hit R R z i)-1))
  let s := branch (c j) (c (j+1)) x
  have h0 : 0 < R := by linarith
  have h1 : (s.card:ℝ) ≤ 25*R :=
    (neighbors (by positivity) (P.branch_range hp hc hr j x)).trans (by linarith)
  have h2 : ((s.filter (hit R R z)).card:ℝ) ≤ 9 := by
    refine (neighbors (by positivity : 0 ≤ 4*(R/R)) (z := R*z) (fun _ hi =>
      (mem_filter.mp hi).2)).trans ?_
    rw [div_self h0.ne']; norm_num
  have h3 : ∑ i ∈ s, f i ≤ 34 := by
    have he (i) : f i ≤ R⁻¹ + flag (hit R R z i) := by
      unfold f
      by_cases h : hit R R z i
      · simp [h,inv_nonneg.mpr h0.le]
      simp [h,exp_neg,exp_log h0]
    refine (sum_le_sum (fun i _ => he i)).trans ?_
    have h4 : (s.card:ℝ) * R⁻¹ ≤ 25 := by rw [← div_eq_mul_inv,div_le_iff₀ h0]; exact h1
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have h5 : ∑ i ∈ s, flag (hit R R z i) = ((s.filter (hit R R z)).card:ℝ) := by simp [flag]
    linarith
  have he (y) (hy : c j y = c j x) :
      exp (price P R Y c j y) * (1/P.cell (c (j+1)) y) =
      f (c (j+1) y) / P.chance (c j) (c (j+1)) y * (1/P.cell (c j) x) := by
    unfold f z price Law.aim Law.chance
    rw [P.forecast_reads _ _ _ hy,P.cell_congr hy]
    have hm := P.cell_pos hp (c j) x
    field_simp
  rw [P.given_cong hp he,Law.mul',P.fibre_test hp (hc.nest j),exp_log (by norm_num : (0:ℝ)<34)]
  exact mul_le_mul_of_nonneg_right h3 (by have := P.cell_pos hp (c j) x; positivity)

lemma aim_sum (hp : P.Full) (hr : 1 ≤ R) (hc : Tiles R Y c) (hy : ∀ x, |Y x| ≤ 1)
    (n : ℕ) {p : ℝ} (hs : ∀ x, P.cell (c n) x ≤ p) :
    P.E (fun x => exp (∑ j ∈ range n, price P R Y c j x)) ≤ exp (log 34*n)*9*p := by
  have hd (j : ℕ) : Reads (c (j+1)) (price P R Y c j) := by
    intro x y he
    unfold price Law.aim
    rw [P.forecast_reads j x y (hc.nest j x y he),he]
  let Z := fun j x => 1/P.cell (c j) x
  have hi : P.E (Z 0) ≤ 9 := by
    have he : P.ticket R (fun _ => 0) 1 c 0 = Z 0 := by
      funext x
      simp [Law.ticket,score,charge,Z]
    rw [← he]
    exact P.ticket_init hp (show Tiles (R^1) Y c by simpa using hc) hy (fun _ => 0)
  have hu := P.process hp hc.nest hd (Z := Z) (R := log 34) (aim_cost P hp hr hc) n
  have hn : 0 ≤ p := by
    have hx : Nonempty Ω := by
      by_contra! h
      have he := P.total
      simp at he
    exact (P.cell_pos hp (c n) hx.some).le.trans (hs _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_left hi (exp_pos _).le)) hn)
  rw [← P.mul']
  apply P.mono
  intro x
  rw [mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  rw [show Z n x = 1/P.cell (c n) x from rfl,one_div,inv_mul_eq_div]
  exact (one_le_div (P.cell_pos hp _ _)).mpr (hs x)

end
end Astra.Orders
