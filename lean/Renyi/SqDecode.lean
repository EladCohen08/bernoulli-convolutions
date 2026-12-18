import Renyi.SqTrack

/-! # Predicting one component of a sum from a coarse observation -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω ι Z : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {a β C T w δ : ℝ}
    {z : (ι → Ω) → Z} {approx : Z → ℝ} {j : ℕ}

def history (z : (ι → Ω) → Z) (a β : ℝ) (X : Ω → ℝ) (j : ℕ) :=
  pair z (fun (x : ι → Ω) i => past a β X j (x i))

def centered (P : Law Ω) (f : Ω → ℝ) (x : Ω) := f x - P.E f
def residual (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) (x : ι → Ω) :=
  ∑ l ∈ univ.erase i, centered P (err a β X j) (x l)

def predicted (P : Law Ω) (z : (ι → Ω) → Z) (approx : Z → ℝ)
    (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) (x : ι → Ω) :=
  symb a (approx (z x) - ∑ l ∈ univ.erase i,
    (β * (digits a β X j (x l):ℝ) + P.E (err a β X j)))

lemma cent_zero (P : Law Ω) (f : Ω → ℝ) : P.E (centered P f) = 0 := by
  unfold centered
  rw [P.sub,P.const,sub_self]

lemma cent_sq (P : Law Ω) (f : Ω → ℝ) :
    P.E (fun x => centered P f x ^ 2) ≤ P.E (fun x => f x ^ 2) := by
  simp only [centered,sub_sq,mul_assoc]
  rw [P.add,P.sub,P.const,P.mul,P.mul']
  nlinarith [sq_nonneg (P.E f)]

omit [Fintype ι] [DecidableEq ι] in
lemma err_var (ha : Good a) (hc : Controls k C) (P : Law Ω) (β : ℝ)
    (X : Ω → ℝ) (j : ℕ) :
    P.E (fun x => centered P (err a β X j) x ^ 2) ≤ pen β C * P.E (costs k β X j) := by
  apply (cent_sq _ _).trans
  rw [← P.mul]
  apply P.mono
  intro x
  apply (err_sq_tight ha hc β X j x).trans
  unfold pen
  exact mul_le_mul_of_nonneg_right (by have := hc.const; gcongr; norm_num) (hc.pos _)

lemma residual_sq (ha : Good a) (hc : Controls k C) (i : ι)
    (hδ : Fintype.card ι * P.E (costs k β X j) ≤ δ) :
    (P.iid ι).E (fun x => residual P a β X j i x ^ 2) ≤ pen β C * δ := by
  let f := centered P (err a β X j)
  unfold residual
  rw [P.joint_square (univ.erase i) (fun _ => f) (fun _ => cent_zero _ _)]
  have h : (univ.erase i).card ≤ Fintype.card ι := card_le_univ _
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ Fintype.card ι * (pen β C * P.E (costs k β X j)) := by
      apply mul_le_mul (by exact_mod_cast h) (err_var ha hc P β X j) (P.nonneg fun _ => sq_nonneg _)
        (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      have := hc.const
      exact mul_le_mul_of_nonneg_left hδ (by unfold pen; positivity)

lemma residual_indep (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) (x : ι → Ω)
    (y : Ω) : residual P a β X j i (update x i y) = residual P a β X j i x := by
  unfold residual
  apply sum_congr rfl
  intro l hl
  rw [update_of_ne (mem_erase.mp hl).1]

lemma residual_eq (P : Law Ω) (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) (x : ι → Ω) :
    residual P a β X j i x =
    (∑ l, steps β X (j+1) (x l)) - steps β X (j+1) (x i) -
      ∑ l ∈ univ.erase i, (β * (digits a β X j (x l):ℝ) + P.E (err a β X j)) := by
  rw [← sum_erase_eq_sub (mem_univ i),← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [steps_succ,centered]
  unfold err
  ring

lemma predicted_read (P : Law Ω) (z : (ι → Ω) → Z) (approx : Z → ℝ)
    (a β : ℝ) (X : Ω → ℝ) (j : ℕ) (i : ι) :
    Reads (history z a β X (j+1)) (predicted P z approx a β X j i) := by
  intro x y e
  obtain ⟨he,hh⟩ := Prod.mk.inj e
  unfold predicted
  change z x = z y at he
  rw [he]
  congr 2
  exact sum_congr rfl fun l _ => by rw [past_read (congrFun hh l) (Nat.lt_succ_self j)]

lemma prediction_error (P : Law Ω) (a : ℝ) (i : ι)
    (hz : ∀ x, |(∑ l, steps β X (j+1) (x l)) - approx (z x)| ≤ w)
    (x : ι → Ω) (h1 : ¬ near a w (steps β X (j+1) (x i)))
    (h2 : |residual P a β X j i x| ≤ w) :
    digits a β X (j+1) (x i) = predicted P z approx a β X j i x := by
  have hh := abs_add_le ((∑ l, steps β X (j+1) (x l)) - approx (z x))
    (-residual P a β X j i x)
  rw [abs_neg] at hh
  have hu := hh.trans (add_le_add (hz x) h2)
  rw [residual_eq,← two_mul] at hu
  apply symb_stable _ (lt_of_not_ge h1)
  convert hu using 2
  ring

lemma prediction_prob (ha : Good a) (hc : Controls k C) (i : ι)
    (hδ : Fintype.card ι * P.E (costs k β X j) ≤ δ) (hw : 0 < w)
    (hz : ∀ x, |(∑ l, steps β X (j+1) (x l)) - approx (z x)| ≤ w)
    (act : Ω → Prop) :
    (P.iid ι).pr (fun x => act (x i) ∧
      digits a β X (j+1) (x i) ≠ predicted P z approx a β X j i x) ≤
    P.pr (fun x => near a w (steps β X (j+1) x)) +
      (P.pr act * (pen β C * δ)) / w^2 := by
  let q := fun x => flag (near a w (steps β X (j+1) x))
  let r := residual P a β X j i
  let t := fun (x : ι → Ω) => flag (act (x i)) * (r x)^2
  have ht (x : ι → Ω) : 0 ≤ t x := mul_nonneg (flag_nonneg _) (sq_nonneg _)
  have h1 := P.independent i (fun x => flag (act x)) (g := fun x => (r x)^2)
    (fun x y => by dsimp [r]; rw [residual_indep])
  have h3 : (P.iid ι).E t ≤ P.pr act * (pen β C * δ) := h1.trans_le
    (mul_le_mul_of_nonneg_left (residual_sq ha hc i hδ) (P.nonneg fun _ => flag_nonneg _))
  have h2 : (P.iid ι).pr (fun x => act (x i) ∧
      digits a β X (j+1) (x i) ≠ predicted P z approx a β X j i x) ≤
      (P.iid ι).E (fun x => q (x i) + t x / w^2) := by
    apply Law.mono
    intro x
    have hp : 0 ≤ q (x i) := flag_nonneg _
    have hp' : 0 ≤ t x / w^2 := div_nonneg (ht _) (sq_nonneg _)
    by_cases he : act (x i) ∧ digits a β X (j+1) (x i) ≠ predicted P z approx a β X j i x
    swap
    · rw [flag_false he]
      exact add_nonneg hp hp'
    rw [flag_true he]
    by_cases hn : near a w (steps β X (j+1) (x i))
    · exact le_add_of_le_of_nonneg (flag_true hn).ge hp'
    have hx : w < |r x| := lt_of_not_ge (fun hh => he.2 (prediction_error P a i hz x hn hh))
    apply le_add_of_nonneg_of_le hp
    rw [one_le_div (by positivity : 0 < w^2)]
    unfold t
    rw [flag_true he.1,one_mul,← sq_abs (r x)]
    exact pow_le_pow_left₀ hw.le hx.le 2
  rw [Law.add,P.marginal i q,Law.div] at h2
  exact h2.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h3 (sq_nonneg w)))

end
end Astra.Square
