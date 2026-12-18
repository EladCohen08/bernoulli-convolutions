import Astra.BellAverage

/-! # Pointwise telescoping over a dyadic range -/
open MeasureTheory Real Finset
namespace Astra.Information
noncomputable section

def scale (r : ℝ) (i : ℕ) := 2^i * r
lemma scale_pos {r : ℝ} (hr : 0 < r) (i) : 0 < scale r i := by unfold scale; positivity
lemma scale_mono {r : ℝ} (hr : 0 < r) : Monotone (scale r) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr.le

variable {F : TestLaw} {r : ℝ}

lemma smear_pos (h : Atomic F) {s : ℝ} (hs : 0 < s) (x) : 0 ≤ smear F bell s x :=
  mul_nonneg (by positivity) (h.positive fun t => (bell_pos _).le)

lemma smear_abs (h : Atomic F) {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ x, |u x| ≤ M * bell x ^ 2) {s : ℝ} (hs : 0 < s) (x) :
    |smear F u s x| ≤ M * smear F bell s x := by
  have he (t) : |testAt x s u t| ≤ M * testAt x s bell t :=
    (ht _).trans (mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_of_le_one_right (bell_pos _).le (bell_le _)) hM)
  unfold smear
  rw [abs_mul,abs_of_pos (by positivity : 0 < s⁻¹),mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor
  · rw [← neg_mul,← h.const_mul]
    exact h.mono fun t => by rw [neg_mul]; exact (abs_le.mp (he t)).1
  rw [← h.const_mul]
  exact h.mono fun t => (abs_le.mp (he t)).2

lemma smear_step (h : Atomic F) (r : ℝ) (i : ℕ) (x : ℝ) :
    smear F psi (scale r (i+1)) x =
      smear F phi (scale r i) x - smear F phi (scale r (i+1)) x := by
  have he : testAt x (scale r (i+1)) psi =
      fun t => 2 * testAt x (scale r i) phi t + (-1) * testAt x (scale r (i+1)) phi t := by
    ext t
    unfold testAt psi
    rw [show 2 * ((x-t)/scale r (i+1)) = (x-t)/scale r i by
      rw [scale,scale,pow_succ',mul_assoc,div_mul_eq_div_div_swap]
      field_simp]
    ring
  unfold smear
  rw [he,h.linear, show scale r (i+1) = 2 * scale r i by unfold scale; rw [pow_succ',mul_assoc],
    mul_inv_rev]
  ring

structure BandFamily (F : TestLaw) (H : ℕ → TestLaw) (r : ℝ) (L : ℕ)
    (M E C : ℝ) : Prop where
  base : Atomic F
  residual : ∀ i < L, Atomic (H i)
  cutoff : ∀ x, |phi x| ≤ M * bell x ^ 2
  mpos : 0 ≤ M
  epos : 0 ≤ E
  cpos : 0 ≤ C
  bound : ∀ i < L, ∀ x, |smear F psi (scale r (i+1)) x| ≤
    E * smear F bell (scale r (i+1)) x + C * smear (H i) bell (scale r (i+1)) x

variable {H : ℕ → TestLaw} {L : ℕ} {M E C : ℝ}

theorem BandFamily.telescope (h : BandFamily F H r L M E C) (hr : 0 < r)
    {i : ℕ} (hi : i ≤ L) (x : ℝ) :
    smear F phi (scale r i) x ≤ M * smear F bell (scale r L) x +
      ∑ j ∈ Ico i L, (E * smear F bell (scale r (j+1)) x +
        C * smear (H j) bell (scale r (j+1)) x) := by
  have hh := sum_le_sum (s := Ico i L) fun j hj =>
    (le_abs_self _).trans (h.bound j (mem_Ico.mp hj).2 x)
  simp_rw [smear_step h.base, ← neg_sub (smear F phi (scale r (_ + 1)) x)
    (smear F phi (scale r _) x)] at hh
  rw [sum_neg_distrib,sum_Ico_sub (fun j => smear F phi (scale r j) x) hi] at hh
  have he := (le_abs_self _).trans (smear_abs h.base h.mpos h.cutoff (scale_pos hr L) x)
  linarith only [hh,he]

end
end Astra.Information
