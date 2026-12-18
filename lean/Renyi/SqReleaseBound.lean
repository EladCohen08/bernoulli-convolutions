import Renyi.SqRelease

/-! # Small conditional probabilities at a release -/
open Real Finset
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {B r : ℝ} {X : Ω → ℝ} {J : Finset ℕ}
    {d : ℕ} (P Q : Law Ω)

omit [Fintype Ω] in
lemma labels_near {x : Ω} {a z : ℝ} (hb : 1 < B)
    (h : B*|B^d*X x+a-z| ≤ 1/8) :
    label B X d x - ⌊128*(B*(z-a))⌋ ∈ Icc (-17:ℤ) 17 := by
  let s := 128*(B^(d+1)*X x)
  let t := 128*(B*(z-a))
  have hh : |s-t| ≤ 16 := by
    rw [show s-t = 128 * (B * (B^d*X x+a-z)) by unfold s t; rw [pow_succ]; ring,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<128),abs_of_pos (by linarith : 0 < B)]
    linarith
  have e : |(⌊s⌋:ℝ)-⌊t⌋| ≤ 17 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,Int.floor_le s,
      Int.floor_le t,Int.lt_floor_add_one s,Int.lt_floor_add_one t]
  have e' : |⌊s⌋-⌊t⌋| ≤ (17:ℤ) := by exact_mod_cast e
  exact mem_Icc.mpr (abs_le.mp e')

lemma given_label (hp : P.Full) (x : Ω) (hb : 1 < B) (hr : 0 < r) (i : ℤ) :
    (P.given (seen B X J d) x).pr
      (fun y => release P B X J r d y ∧ label B X d y = i) ≤ threshold P B X r d := by
  by_cases hy : ∃ y, seen B X J d y = seen B X J d x ∧
      release P B X J r d y ∧ label B X d y = i
  · obtain ⟨y,he,hy,hl⟩ := hy
    apply le_trans _ (conditional_release P hp he hy)
    rw [Law.cell_eq,Law.pr,Law.pr]
    exact P.given_mono hp fun u hu =>
      flag_mono fun e => seen_step (hu.trans he.symm) (fun _ => e.2.trans hl.symm)
  rw [Law.pr]
  apply le_trans _ (threshold_pos P hb hr d).le
  rw [← (Law.const (P.given (seen B X J d) x) 0)]
  exact P.given_mono hp fun y he => (flag_false (fun h => hy ⟨y,he,h⟩)).le

lemma small_release (hp : P.Full) (x : Ω) (hb : 1 < B) (hr : 0 < r)
    (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (a : ℝ) :
    (P.given (seen B X J d) x).Small (fun y => flag (release P B X J r d y))
      (fun y => B^d*X y+a) B (35*threshold P B X r d) := by
  intro z
  let l := ⌊128*(B*(z-a))⌋
  let I := Icc (-17:ℤ) 17
  have h1 := sum_le_sum (s := I) (fun i _ =>
    given_label P (X := X) (J := J) (d := d) hp x hb hr (i+l))
  rw [sum_const,show I.card = 35 by decide,nsmul_eq_mul,Nat.cast_ofNat] at h1
  refine le_trans ?_ h1
  simp only [Law.pr,← Law.sumE]
  apply Law.mono
  intro y
  rw [← flag_and]
  by_cases he : release P B X J r d y ∧ B*|B^d*X y+a-z| ≤ 1/8
  · have hi : label B X d y-l ∈ I := labels_near hb he.2
    refine le_trans ?_ (single_le_sum (fun _ _ => flag_nonneg _) hi)
    rw [sub_add_cancel]
    exact flag_mono fun h => ⟨h.1,rfl⟩
  rw [flag_false he]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma present_release (hp : P.Full) (x : Ω) (hb : 1 < B) (hr : 0 < r)
    (X : Ω → ℝ) (J : Finset ℕ) (z : ℝ) :
    P.E (fun y => flag (release P B X J r 0 y) * flag (B*|X y-z| ≤ 1/8))
      ≤ 35*(r*peak P B X) := by
  have he : (P.given (seen B X J 0) x).w = P.w := by
    funext y
    rw [P.given_w hp,ite_eq_left (seen_zero ..),initial_cell,div_one]
  have h := small_release P hp x hb hr X J 0 0 z
  simpa only [Law.closeMass,Law.E,he,threshold,ite_true,pow_zero,one_mul,add_zero] using h

end
end Astra.Square.Delay
