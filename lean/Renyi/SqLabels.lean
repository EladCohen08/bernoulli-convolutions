import Renyi.SqDelays

/-! # A block observation that is revealed only at occupied scales -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
namespace Delay

variable {Ω : Type} {B : ℝ} {X : Ω → ℝ} {J : Finset ℕ} {d e : ℕ}

def label (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) := ⌊128*(B^(d+1)*X x)⌋

def seen (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (x : Ω) (i : ℕ) : ℤ :=
  if i ∈ J ∧ i < d then label B X i x else 0

def representative (X : Ω → ℝ) (c : Ω → ℕ → ℤ) (a : ℕ → ℤ) :=
  if h : ∃ y, c y = a then X h.choose else 0

def approx (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (x : Ω) :=
  representative X (seen B X J d) (seen B X J d x)

lemma approx_reads : Reads (seen B X J d) (approx B X J d) :=
  fun _ _ he => congrArg (representative X _) he

lemma seen_zero (x y : Ω) : seen B X J 0 x = seen B X J 0 y := by
  funext i
  simp [seen]

lemma seen_earlier (h : d ≤ e) : Reads (seen B X J e) (seen B X J d) := by
  intro x y he
  funext i
  by_cases hh : i ∈ J ∧ i < d
  · have hh' : i ∈ J ∧ i < e := ⟨hh.1,hh.2.trans_le h⟩
    simpa only [seen,ite_eq_left hh',ite_eq_left hh] using congrFun he i
  simp only [seen,ite_eq_right hh]

lemma seen_step {x y : Ω} (h : seen B X J d x = seen B X J d y)
    (he : d ∈ J → label B X d x = label B X d y) :
    seen B X J (d+1) x = seen B X J (d+1) y := by
  funext i
  by_cases hh : i = d
  · subst i
    by_cases hd : d ∈ J
    · simp [seen,hd,he hd]
    simp [seen,hd]
  simpa only [seen,show i < d ↔ i < d+1 by omega] using congrFun h i

lemma same_label {x y : Ω} (hb : 0 < B) (he : label B X d x = label B X d y) :
    B^(d+1) * |X x-X y| ≤ 1/128 := by
  let t := fun z => 128*(B^(d+1)*X z)
  have hh : ⌊t x⌋ = ⌊t y⌋ := he
  have hx := Int.floor_le (t x)
  have hx' := Int.lt_floor_add_one (t x)
  rw [hh] at hx hx'
  have hl : |t x - t y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (t y),Int.lt_floor_add_one (t y)]
  unfold t at hl
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos (pow_pos hb _),
    abs_of_pos (by norm_num : (0:ℝ)<128)] at hl
  linarith

lemma diameter (hJ : Delays B X J) (hb : 1 < B) (hx : ∀ x, |X x| ≤ 1/512)
    {x y : Ω} (he : seen B X J d x = seen B X J d y) :
    B^d * |X x-X y| ≤ 1/128 := by
  induction d with
  | zero => rw [pow_zero,one_mul]; linarith [hx x,hx y,abs_sub (X x) (X y)]
  | succ d ih =>
    have hd := ih (seen_earlier (Nat.le_succ _) x y he)
    by_contra! hh
    have hi : d ∈ J := hJ.has d ⟨x,y,hd,hh⟩
    have hl : label B X d x = label B X d y := by simpa [seen,hi] using congrFun he d
    exact hh.not_ge (same_label (by linarith) hl)

lemma approx_error (hJ : Delays B X J) (hb : 1 < B) (hx : ∀ x, |X x| ≤ 1/512)
    (d : ℕ) (x : Ω) :
    B^d * |approx B X J d x-X x| ≤ 1/128 := by
  have hh : ∃ y, seen B X J d y = seen B X J d x := ⟨x,rfl⟩
  rw [approx,representative,dite_eq_left hh]
  exact diameter hJ hb hx hh.choose_spec

lemma final (hJ : Delays B X J) (hb : 1 < B) (hx : ∀ x, |X x| ≤ 1/512)
    (hd : ∀ i ∈ J, i < d) : Reads (seen B X J d) X := by
  intro x y he
  by_contra e
  have h : 0 < |X x-X y| := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/128 / |X x-X y|) hb
  have he' : seen B X J m x = seen B X J m y := by
    funext i
    by_cases hi : i ∈ J ∧ i < m
    · simpa [seen,hi.1,hi.2,hd i hi.1] using congrFun he i
    simp only [seen,ite_eq_right hi]
  exact ((div_lt_iff₀ h).mp hm).not_ge (diameter hJ hb hx he')

end Delay
end
end Astra.Square
