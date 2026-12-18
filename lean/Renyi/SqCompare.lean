import Renyi.SqPotential

/-! # Discrete comparison of Fourier energy with weighted interval probabilities -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def windowC := 40960 * wire
lemma windowC_one : 1 ≤ windowC := by unfold windowC; linarith [wire_ge]
lemma windowC_pos : 0 < windowC := zero_lt_one.trans_le windowC_one

variable {Ω : Type} [Fintype Ω] {F X : Ω → ℝ} {R p : ℝ}

namespace Law
variable (P : Law Ω)
def wave (F X : Ω → ℝ) (t : ℝ) := P.E (fun x => F x * cos (t*X x))

lemma kernel_mean (F X : Ω → ℝ) (m : ℕ) (a : ℤ) :
    ∑ i ∈ range m, ∑ j ∈ range m, P.wave F X ((a+((i:ℤ)-j):ℤ):ℝ) =
    P.E (fun x => F x * (cos (a*X x)*kernel m (X x))) := by
  simp only [wave,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  simp_rw [show ∀ i : ℕ, (∑ j ∈ range m, P.E (fun y =>
    F y * cos ((↑a+((i:ℝ)-j))*X y))) =
    P.E (fun y => ∑ j ∈ range m, F y * cos ((↑a+((i:ℝ)-j))*X y))
    by intro i; rw [← P.sumE]]
  rw [← P.sumE]
  simp_rw [← mul_sum,kernel_shift]

lemma upper_window (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x)
    (hx : ∀ x, 0 < F x → |X x| ≤ 1)
    (hw : ∀ i : ℤ, 0 ≤ P.wave F X i) (hp : 0 ≤ p)
    (hs : P.Small F X R p) (z : ℝ) (s : Finset ℤ)
    (hi : ∀ i ∈ s, |(i:ℝ)-z| ≤ 12*R) :
    ∑ i ∈ s, P.wave F X i ≤ windowC * R * p := by
  have h0 : 0 < R := by linarith
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (span_pos R))
  refine (lattice_over hR z s hi _ hw).trans ?_
  let m := 32*spanSize R
  rw [P.kernel_mean]
  calc
    _ ≤ P.E (fun x => 10240*R^2 * (F x * pot 1 (8*R*X x))) := by
      apply P.mono
      intro x
      rcases (hf x).eq_or_lt with e|e
      · simp [← e]
      rw [mul_left_comm (10240*R^2)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (kernel_nonneg _ _) (cos_le_one _)).trans
          (kernel_envelope hR (hx x e))) e.le
    _ ≤ _ := by
      rw [P.mul]
      refine (mul_le_mul_of_nonneg_left (P.pot_average hR hf hp hs) (by positivity)).trans ?_
      have hh := mul_le_mul_of_nonneg_right (span_ge R) (show 0 ≤ windowC*R*p from
        mul_nonneg (mul_nonneg windowC_pos.le h0.le) hp)
      unfold windowC at *
      linarith only [hh]

lemma lower_gate (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x)
    (f : ℤ → ℝ) (h0 : ∀ i, 0 ≤ f i) (hw : ∀ i : ℤ, P.wave F X i ≤ f i) :
    R * P.E (fun x => F x * flag (R * |X x| ≤ 1)) ≤ 2 * ∑ i ∈ frame R, f i := by
  let m := spanSize R
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (span_pos R)
  have hh := P.kernel_mean F X m 0
  simp only [Int.cast_zero,zero_mul,cos_zero,one_mul,zero_add] at hh
  have h1 : ((m:ℝ)^2/2) * P.E (fun x => F x * flag (R * |X x| ≤ 1)) ≤ (m:ℝ) * ∑ i ∈ frame R, f i := by
    refine le_trans ?_ (lattice_under hR f h0)
    refine le_trans ?_ (sum_le_sum (s := range m) fun i _ => sum_le_sum
      (s := range m) fun j _ => hw ((i:ℤ)-j))
    rw [hh,← mul]
    apply P.mono
    intro x
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hf x)
    by_cases he : R*|X x| ≤ 1
    · rw [flag_true he,mul_one]
      exact kernel_lower (span_member hR) (by linarith)
    rw [flag_false he,mul_zero]
    exact kernel_nonneg _ _
  have h2 : 0 ≤ P.E (fun x => F x * flag (R * |X x| ≤ 1)) :=
    P.nonneg fun x => mul_nonneg (hf x) (flag_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_right (span_ge R) h2)
  apply le_of_mul_le_mul_left _ hp
  change (m:ℝ) * (m * _) ≤ _
  linarith only [h1]


lemma lower_window (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x)
    (f : ℤ → ℝ) (h0 : ∀ i, 0 ≤ f i) (hw : ∀ i : ℤ, P.wave F X i ≤ f i) :
    R * P.closeMass F X R 0 ≤ 2 * ∑ i ∈ frame R, f i := by
  refine le_trans ?_ (P.lower_gate hR hf f h0 hw)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact P.mono fun x => mul_le_mul_of_nonneg_left (flag_mono (by
    rw [sub_zero]; intro he; linarith)) (hf x)

end Law
end
end Astra.Square
