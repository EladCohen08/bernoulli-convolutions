import Renyi.FHistory

/-!
# Two nested grids

At scale j the mesh is between a third of and one times the inverse
geometric scale. One grid contains any sufficiently short interval in a
single cell. No arithmetic restriction is placed on the ratio.
-/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section
variable {β x y : ℝ} {j k : ℕ} {g : Bool}

def power (β : ℝ) (j : ℕ) :=
  Nat.find (pow_unbounded_of_one_lt (β^j) (by norm_num : (1:ℝ) < 3))
def zoom (β : ℝ) (j : ℕ) := (3:ℝ)^(power β j)
def shift (g : Bool) : ℝ := if g then 1/2 else 0
def grid (β : ℝ) (g : Bool) (j : ℕ) (x : ℝ) := ⌊zoom β j * x + shift g⌋

lemma zoom_lt (β : ℝ) (j : ℕ) : β^j < zoom β j :=
  Nat.find_spec (pow_unbounded_of_one_lt (β^j) (by norm_num : (1:ℝ) < 3))

lemma zoom_le (hb : 1 < β) (j : ℕ) : zoom β j ≤ 3 * β^j := by
  unfold zoom
  generalize he : power β j = k
  cases k with
  | zero => linarith [one_le_pow₀ (n := j) hb.le,show (3:ℝ)^0=1 from pow_zero _]
  | succ k =>
    have h : (3:ℝ)^k ≤ β^j := le_of_not_gt (fun h =>
      (show ¬power β j ≤ k by omega) (Nat.find_min' _ h))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma power_mono (hb : 1 < β) (h : j ≤ k) : power β j ≤ power β k :=
  Nat.find_min' _ (lt_of_le_of_lt (pow_le_pow_right₀ hb.le h) (zoom_lt β k))

lemma triple (g : Bool) {s t : ℝ}
    (he : ⌊3*s + shift g⌋ = ⌊3*t + shift g⌋) :
    ⌊s + shift g⌋ = ⌊t + shift g⌋ := by
  have h (s t : ℝ) (h' : ⌊3*s + shift g⌋ = ⌊3*t + shift g⌋) :
      ⌊s + shift g⌋ ≤ ⌊t + shift g⌋ := by
    let a : ℤ := if g then 1 else 0
    have ha : (a:ℝ) = 2 * shift g := by cases g <;> norm_num [shift,a]
    have hl : 3 * ⌊s + shift g⌋ - a ≤ ⌊3*s + shift g⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le (s+shift g)]
    rw [h'] at hl
    have hu := (Int.le_floor.mp hl)
    push_cast at hu
    exact Int.le_floor.mpr (by linarith)
  exact le_antisymm (h s t he) (h t s he.symm)

lemma grid_nest (hb : 1 < β) (h : j ≤ k) (he : grid β g k x = grid β g k y) :
    grid β g j x = grid β g j y := by
  suffices ∀ a b : ℕ, a ≤ b →
      ⌊(3:ℝ)^b*x + shift g⌋ = ⌊(3:ℝ)^b*y + shift g⌋ →
      ⌊(3:ℝ)^a*x + shift g⌋ = ⌊(3:ℝ)^a*y + shift g⌋ from
    this _ _ (power_mono hb h) he
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact id
  | succ b _ ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    exact fun e => ih (triple g e)

lemma grid_close (he : grid β g j x = grid β g j y) : β^j * |x-y| ≤ 1 := by
  have h := floor_close (s := zoom β j * x + shift g) (t := zoom β j * y + shift g) he
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos
    (show 0 < zoom β j by unfold zoom; positivity)] at h
  exact (mul_le_mul_of_nonneg_right (zoom_lt β j).le (abs_nonneg _)).trans h

lemma off_edge (s : ℝ) : ∃ g, 1/4 ≤ gap (s + shift g) := by
  have h := gap_sub (s+1/2) s
  rw [add_sub_cancel_left] at h
  have hh : 1/2 ≤ gap (1/2) := by norm_num [gap,round]
  by_cases he : 1/4 ≤ gap s
  · exact ⟨false,by simpa [shift] using he⟩
  exact ⟨true,by simp only [shift,↓reduceIte]; linarith⟩

lemma grid_good (hb : 1 < β) (j : ℕ) (x : ℝ) :
    ∃ g, ∀ y, 16 * β^j * |x-y| ≤ 1 → grid β g j x = grid β g j y := by
  obtain ⟨g,hg⟩ := off_edge (zoom β j*x)
  refine ⟨g,fun y he => symb_stable (u := 3/16) ?_ (lt_of_lt_of_le (by norm_num) hg)⟩
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < zoom β j by unfold zoom; positivity)]
  have hh := mul_le_mul_of_nonneg_right (zoom_le hb j) (abs_nonneg (x-y))
  linarith

variable {Ω C : Type} {X : Ω → ℝ} {c : Ω → C}

lemma select_grid (hb : 1 < β) (hf : Fine β X j c) :
    ∃ f : Ω → Bool, Reads c f ∧ Reads c (fun x => grid β (f x) j (X x)) := by
  let ok := fun x g => ∀ y, c x = c y → grid β g j (X x) = grid β g j (X y)
  have hs (x : Ω) : ∃ g, ok x g := by
    obtain ⟨g,hg⟩ := grid_good hb j (X x)
    refine ⟨g,fun y he => hg _ ?_⟩
    have h := hf x y he
    rwa [level,level,← mul_sub,abs_mul,abs_of_pos (show 0 < 16 * β^j by positivity)] at h
  let f := fun x => if ok x false then false else true
  have hr : Reads c f := by
    intro x y h
    have hxy (x y : Ω) (h : c x = c y) (ha : ok x false) : ok y false :=
      fun z hz => (ha y h).symm.trans (ha z (h.trans hz))
    have hh := propext (Iff.intro (hxy x y h) (hxy y x h.symm))
    simp only [f,hh]
  refine ⟨f,hr,?_⟩
  intro x y h
  simp only [← hr x y h]
  have ho : ok x (f x) := by
    unfold f
    split
    next h' => exact h'
    next h' =>
      obtain ⟨g,hg⟩ := hs x
      cases g
      · exact (h' hg).elim
      · exact hg
  exact ho y h

end
end Astra.Free
