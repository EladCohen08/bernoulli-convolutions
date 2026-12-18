import Renyi.SqLabels

/-! # Every outcome releases a definite amount of information in one slot -/
open Real Finset
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {B r : ℝ} {X : Ω → ℝ} {J : Finset ℕ}
    {d : ℕ} (P : Law Ω)

/-- Maximal concentration in one interval of length 1/(4B), with a uniform floor. -/
def peak (B : ℝ) (X : Ω → ℝ) := max (1/B) (sSup (Set.range (smallPr P X B)))

lemma peak_lower (B : ℝ) (X : Ω → ℝ) : 1/B ≤ peak P B X := le_max_left _ _

lemma peak_dominates (B : ℝ) (X : Ω → ℝ) (z : ℝ) :
    smallPr P X B z ≤ peak P B X := by
  have h : BddAbove (Set.range (smallPr P X B)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨u,rfl⟩
    exact P.le (fun _ => flag_one _)
  exact (le_csSup h (Set.mem_range_self z)).trans (le_max_right _ _)

lemma peak_upper {β : ℝ} {k : ℝ → ℝ} {n : ℕ}
    (hx : Realizes β k n P X) (hb : 1 < β) (hz : k 0 = 0) :
    peak P (β^n) X ≤ 2*mass β k n/β^n := by
  have h0 : 0 < β := by linarith
  refine max_le (div_le_div_of_nonneg_right (by linarith [mass_one h0 hz n])
    (by positivity)) (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨u,rfl⟩
  exact hx.small hb u

def threshold (B : ℝ) (X : Ω → ℝ) (r : ℝ) (d : ℕ) := r * (if d = 0 then peak P B X else 1)
def release (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r : ℝ) (d : ℕ) (x : Ω) :=
  P.chance (seen B X J d) (seen B X J (d+1)) x ≤ threshold P B X r d

lemma threshold_pos (hb : 1 < B) (hr : 0 < r) (d : ℕ) : 0 < threshold P B X r d := by
  unfold threshold
  split
  · exact mul_pos hr ((one_div_pos.mpr (by linarith : 0 < B)).trans_le (peak_lower P B X))
  exact mul_pos hr zero_lt_one

lemma initial_cell (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (x : Ω) :
    P.cell (seen B X J 0) x = 1 := by
  rw [Law.cell_eq,Law.pr]
  exact (P.cong (g := fun _ => 1) fun _ => flag_true (seen_zero _ _)).trans (P.const _)

lemma reveal_product (hp : P.Full) (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (x : Ω) (m : ℕ) :
    (∏ i ∈ range m, P.chance (seen B X J i) (seen B X J (i+1)) x) = P.cell (seen B X J m) x := by
  induction m with
  | zero => simp [initial_cell]
  | succ m ih =>
    rw [prod_range_succ,ih,Law.chance,mul_div_cancel₀ _ (P.cell_pos hp _ _).ne']

lemma eventual_reveal (hp : P.Full) (hJ : Delays B X J) (hb : 1 < B)
    (hx : ∀ x, |X x| ≤ 1/512) (x : Ω) :
    (∏ i ∈ J, P.chance (seen B X J i) (seen B X J (i+1)) x) ≤ P.cell X x := by
  let m := J.max' ⟨0,hJ.zero⟩ + 1
  have hm : ∀ i ∈ J, i < m := fun i hi => Nat.lt_succ_of_le (le_max' _ _ hi)
  have hsub : J ⊆ range m := fun i hi => mem_range.mpr (hm i hi)
  refine le_trans ?_ (P.cell_mono (final hJ hb hx hm) x)
  rw [← reveal_product P hp B X J x m]
  refine (prod_subset hsub ?_).le
  intro i _ hi
  have he : seen B X J (i+1) = seen B X J i := by
    funext y j
    by_cases h : j = i
    · simp [seen,h,hi]
    simp only [seen,show j < i+1 ↔ j < i by omega]
  rw [he,Law.chance,div_self (P.cell_pos hp _ _).ne']

theorem has_release (hp : P.Full) (hJ : Delays B X J) (hb : 1 < B)
    (hx : ∀ x, |X x| ≤ 1/512) (hr : 0 < r) (x : Ω)
    (he : P.cell X x ≤ r^J.card * peak P B X) :
    ∃ d ∈ J, release P B X J r d x := by
  by_contra! hh
  let g := fun i => P.chance (seen B X J i) (seen B X J (i+1)) x
  have hh' (d) (hd : d ∈ J) : threshold P B X r d < g d := lt_of_not_ge (hh d hd)
  have ht : ∏ i ∈ J, threshold P B X r i = r^J.card * peak P B X := by
    simp only [threshold,prod_mul_distrib,prod_const,prod_ite_eq',ite_eq_left hJ.zero]
  have hgt : ∏ i ∈ J, threshold P B X r i < ∏ i ∈ J, g i := by
    rw [← mul_prod_erase J _ hJ.zero,← mul_prod_erase J g hJ.zero]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hh' _ hJ.zero)
      (prod_le_prod₀ (fun _ _ => (threshold_pos P hb hr _).le)
        (fun i hi => (hh' i (mem_erase.mp hi).2).le))
      (threshold_pos P hb hr 0).le (prod_pos (fun _ _ => P.chance_pos hp _ _ _))
  rw [ht] at hgt
  exact hgt.not_ge ((eventual_reveal P hp hJ hb hx x).trans he)

lemma conditional_release (hp : P.Full) {x y : Ω} (h : seen B X J d y = seen B X J d x)
    (hr : release P B X J r d y) :
    (P.given (seen B X J d) x).cell (seen B X J (d+1)) y ≤ threshold P B X r d := by
  rw [P.cell_given hp (seen_earlier (Nat.le_succ d)) h]
  exact hr

end
end Astra.Square.Delay
