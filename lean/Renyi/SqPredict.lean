import Renyi.SqInfo

/-!
# Prediction at one level

Use a default child when all alternatives are rare. Otherwise approximate
one coordinate from a quantization of the total and the other histories.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A B C : Type} [Fintype Ω]
namespace Law
variable (P : Law Ω)

def active (c : Ω → A) (d u : Ω → B) (T : ℝ) (x : Ω) : Prop :=
  ∃ y, c y = c x ∧ d y ≠ u y ∧ P.inc c d y < T
def rare (c : Ω → A) (d : Ω → B) (T : ℝ) (x : Ω) :=
  flag (T ≤ P.inc c d x) * P.inc c d x

lemma active_read (c : Ω → A) (d u : Ω → B) (T : ℝ) :
    Reads c (P.active c d u T) := fun x y h => by simp only [active,h]

lemma rare_nn (hp : P.Full) (c : Ω → A) (d : Ω → B) (T : ℝ) (x : Ω) :
    0 ≤ P.rare c d T x := mul_nonneg (flag_nonneg _) (P.inc_nn hp _ _ _)

lemma active_le (hp : P.Full) (c : Ω → A) (d : Ω → B) {u : Ω → B}
    (hu : Reads c u) (T : ℝ) :
    P.pr (P.active c d u T) ≤ exp T * P.pr (fun x => d x ≠ u x) := by
  unfold pr
  rw [← P.tower hp c (fun x => flag (d x ≠ u x)),← mul]
  apply P.mono
  intro x
  by_cases h : P.active c d u T x
  · rw [flag_true h]
    obtain ⟨y,hy,hne,hg⟩ := h
    rw [inc,neg_lt] at hg
    have h1 := (lt_log_iff_exp_lt (P.prob_pos hp c d y)).mp hg
    rw [exp_neg] at h1
    have h2 := (inv_le_iff_one_le_mul₀ (exp_pos T)).mp h1.le
    rw [mul_comm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos T).le)
    rw [← P.prob_cond hp,cell_eq,← P.given_congr hy]
    refine P.given_mono hp fun z hz => flag_mono fun hd => ?_
    rw [hd,hu z y hz]
    exact hne
  rw [flag_false h]
  exact mul_nonneg (exp_pos _).le (nonneg _ fun _ => flag_nonneg _)

lemma predict_cond (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω)
    (b : B) (R : ℝ) :
    (P.given c x).E (P.inc c d) ≤ R * (P.given c x).pr (fun y => d y ≠ b) +
      exp (-R) * (branch c d x).card := by
  let u := fun t => exp (-(R * flag (t ≠ b)))
  have hu : (∑ t ∈ branch c d x, u t) ≤ 1 + exp (-R) * (branch c d x).card := by
    calc
      _ ≤ ∑ t ∈ branch c d x, ((if t = b then 1 else 0) + exp (-R)) := by
        apply sum_le_sum
        intro t _
        by_cases he : t = b
        · simp [u,he,(exp_pos (-R)).le]
        simp [u,he]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_comm (exp _)]
        gcongr
        split <;> norm_num
  have h := P.cond_gibbs hp c d x u (fun _ _ => exp_pos _)
  simp only [u,log_exp,neg_neg,mul] at h
  unfold pr
  linarith only [h,hu]

lemma inactive_cond (hp : P.Full) (c : Ω → A) (d : Ω → B) {u : Ω → B}
    (hu : Reads c u) {T : ℝ} (hT : 1 ≤ T) (x : Ω) (hi : ¬P.active c d u T x) :
    (P.given c x).E (P.inc c d) ≤ 2 * (P.given c x).E (P.rare c d T) := by
  let Q := P.given c x
  have he : Q.E (fun y => flag (d y = u x) / P.prob c d y) ≤ 1 := by
    rw [P.branch_count hp c d x (fun t => flag (t = u x))]
    simp only [flag,sum_ite_eq']
    split <;> norm_num
  have h : Q.E (P.inc c d) ≤ Q.E (fun y => 2 * P.rare c d T y +
      flag (d y = u x) / P.prob c d y - 1) := by
    apply P.given_mono hp
    intro y hy
    by_cases hd : d y = u x
    · rw [flag_true hd,one_div]
      have ht := log_le_sub_one_of_pos (inv_pos.mpr (P.prob_pos hp c d y))
      rw [log_inv] at ht
      change P.inc c d y ≤ _ at ht
      linarith only [ht,P.rare_nn hp c d T y]
    have h1 : T ≤ P.inc c d y :=
      le_of_not_gt fun he => hi ⟨y,hy,by rw [hu y x hy]; exact hd,he⟩
    rw [rare,flag_true h1,flag_false hd,zero_div]
    linarith only [h1,hT]
  rw [Q.sub,Q.add,Q.mul,Q.const] at h
  linarith only [h,he]

lemma predict (hp : P.Full) {c : Ω → A} (d : Ω → B) {e : Ω → C}
    (he : Reads e c) {u v : Ω → B} (hu : Reads c u) (hv : Reads e v)
    {T : ℝ} (hT : 1 ≤ T) {R : ℝ}
    {M : ℝ} (hM : ∀ x, ((branch c d x).card:ℝ) ≤ M) :
    P.CI e d ≤ 2 * P.E (P.rare c d T) +
      exp (-R) * M * P.pr (P.active c d u T) +
      R * P.pr (fun x => P.active c d u T x ∧ d x ≠ v x) := by
  let act := P.active c d u T
  have h1 : P.E (fun x => flag (¬act x) * P.inc e d x) ≤
      2 * P.E (P.rare c d T) := by
    have ha : Reads c (fun x => flag (¬act x)) :=
      fun x y eq => by dsimp [act]; rw [P.active_read c d u T x y eq]
    rw [← P.tower_mul hp (he.trans ha)]
    refine (P.mono (g := fun x => flag (¬act x) * (P.given e x).E (P.inc c d))
      fun x => mul_le_mul_of_nonneg_left (P.cond_reduces hp he d x) (flag_nonneg _)).trans ?_
    rw [P.tower_mul hp (he.trans ha),← P.tower_mul hp ha,← P.tower hp c (P.rare c d T),← mul]
    apply P.mono
    intro x
    by_cases hx : act x
    · rw [flag_false (not_not.mpr hx),zero_mul]
      exact mul_nonneg (by norm_num) (nonneg _ (P.rare_nn hp c d T))
    rw [flag_true hx,one_mul]
    exact P.inactive_cond hp c d hu hT x hx
  have h2 : P.E (fun x => flag (act x) * P.inc e d x) ≤
      exp (-R) * M * P.pr act + R * P.pr (fun x => act x ∧ d x ≠ v x) := by
    have ha : Reads e (fun x => flag (act x)) :=
      fun x y eq => congrArg flag (P.active_read c d u T _ _ (he x y eq))
    simp only [pr,flag_and]
    rw [← P.tower_mul hp ha,← P.tower_mul hp ha (fun x => flag (d x ≠ v x)),
      ← P.mul,← P.mul,← P.add]
    apply P.mono
    intro x
    have h3 := P.predict_cond hp e d x (v x) R
    have h4 : ((branch e d x).card:ℝ) ≤ M := by
      apply le_trans _ (hM x)
      norm_cast
      apply card_le_card
      unfold branch
      apply image_mono d
      exact fun y hy => mem_filter.mpr ⟨mem_univ _, he y x (mem_filter.mp hy).2⟩
    have hv' : (P.given e x).pr (fun y => d y ≠ v x) =
        (P.given e x).E (fun y => flag (d y ≠ v y)) :=
      P.given_cong hp fun y hy => by rw [hv y x hy]
    rw [hv'] at h3
    have h5 := h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (exp_pos _).le))
    linarith only [mul_le_mul_of_nonneg_left h5 (flag_nonneg (act x))]
  have hh : P.CI e d = P.E (fun x => flag (¬act x) * P.inc e d x) +
      P.E (fun x => flag (act x) * P.inc e d x) := by
    rw [← P.add]
    exact P.cong fun x => by rw [flag_not]; ring
  rw [hh,add_assoc]
  exact add_le_add h1 h2

end Law
end
end Astra.Square
