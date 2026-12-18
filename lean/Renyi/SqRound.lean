import Renyi.SqCopies
import Renyi.SqRare

/-! # Rounding with one offset for the whole trajectory -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def gap (t : ℝ) := |t - round t|
def Good (a : ℝ) : Prop := 1/4 ≤ a ∧ a ≤ 3/4
def symb (a x : ℝ) : ℤ := ⌊x + a⌋
def near (a w x : ℝ) := gap (x+a) ≤ 2*w

variable {x y a b w : ℝ}
lemma gap_nonneg (x : ℝ) : 0 ≤ gap x := abs_nonneg _
lemma gap_le (x : ℝ) (z : ℤ) : gap x ≤ |x - z| := round_le x z

lemma gap_sub (x y : ℝ) : gap (x-y) ≤ gap x + gap y := by
  refine (gap_le _ (round x - round y)).trans ?_
  rw [Int.cast_sub,show x-y-((round x:ℝ)-round y) = (x-round x)-(y-round y) by ring]
  exact abs_sub _ _

lemma gap_neg (x : ℝ) : gap (-x) = gap x := by
  have h (x : ℝ) : gap (-x) ≤ gap x := by simpa [gap] using gap_sub 0 x
  exact le_antisymm (h x) (by simpa using h (-x))

lemma gap_half {x : ℝ} (h : |x| < 1/2) : gap x = |x| := by
  have he := abs_lt.mp h
  simp [gap,round_eq_zero_iff.mpr ⟨he.1.le,he.2⟩]

lemma gap_good (ha : Good a) : 1/4 ≤ gap a := by
  unfold gap
  rw [abs_sub_round_eq_min,Int.fract,Int.floor_eq_zero_iff.mpr
    ⟨by linarith [ha.1],by linarith [ha.2]⟩,Int.cast_zero,sub_zero]
  exact le_min ha.1 (by linarith [ha.2])

lemma symb_bound (ha : Good a) (x : ℝ) : |x - symb a x| ≤ 3/4 := by
  unfold symb
  exact abs_le.mpr ⟨by linarith [ha.2,Int.floor_le (x+a)],
    by linarith [ha.1,Int.lt_floor_add_one (x+a)]⟩
lemma symb_of_close (ha : Good a) {z : ℤ} (h : |x-z| < 1/4) : symb a x = z := by
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith [(abs_lt.mp h).1,ha.1],by linarith [(abs_lt.mp h).2,ha.2]⟩
lemma symb_error (ha : Good a) (x : ℝ) : |x - symb a x| ≤ 3 * gap x := by
  by_cases h : gap x < 1/4
  · rw [symb_of_close ha (show |x - round x| < 1/4 from h)]
    unfold gap
    linarith [abs_nonneg (x - round x)]
  linarith [symb_bound ha x]

lemma symb_stable {u : ℝ} (he : |x-y| ≤ u) (h : u < gap (x+a)) :
    symb a x = symb a y := by
  have hx : (symb a x:ℝ) ≤ x+a := Int.floor_le _
  have hx' : x+a < (symb a x:ℝ)+1 := Int.lt_floor_add_one _
  have h1 := gap_le (x+a) (symb a x)
  have h2 := gap_le (x+a) (symb a x+1)
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h1
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (sub_nonpos.mpr hx'.le)] at h2
  symm
  exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_le.mp he).2],by linarith [(abs_le.mp he).1]⟩

lemma near_cost (ha : Good a) (hw : w ≤ 1/16) (h : near a w x) : 1/8 ≤ gap x := by
  have h1 := gap_sub (x+a) x
  rw [add_sub_cancel_left] at h1
  unfold near at h
  linarith [gap_good ha]

lemma symb_sep (ha : Good a) (h : symb a y ≠ symb a x) :
    1/8 ≤ gap y ∨ 1/8 ≤ |x-y| := by
  by_cases hx : 1/8 ≤ |x-y|
  · exact Or.inr hx
  left
  have hu : gap (y+a) ≤ 1/8 := le_of_not_gt fun ht =>
    h (symb_stable (by rw [abs_sub_comm]; exact le_of_not_ge hx) ht)
  exact near_cost ha (le_refl (1/16)) (by unfold near; linarith)

def mesh (m : ℕ) : ℝ := 1 / (16 * m)
def offset (m i : ℕ) : ℝ := 1/4 + i/(2 * (m:ℝ))

lemma offset_good {i m : ℕ} (hi : i < m) : Good (offset m i) := by
  have hi' : (i:ℝ) < m := by exact_mod_cast hi
  have hm : 0 < (m:ℝ) := (Nat.cast_nonneg _).trans_lt hi'
  unfold offset Good
  have h := (div_lt_iff₀ (show 0 < 2*(m:ℝ) by positivity)).mpr
    (show (i:ℝ) < 1/2 * (2*(m:ℝ)) by linarith)
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma mesh_bounds {m : ℕ} (hm : 0 < m) : 0 < mesh m ∧ mesh m ≤ 1/16 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold mesh
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

lemma offset_disjoint {i j m : ℕ} (hi : i < j) (hj : j < m)
    (h1 : near (offset m i) (mesh m) x) (h2 : near (offset m j) (mesh m) x) : False := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hhi : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have hhj : (j:ℝ) < m := by exact_mod_cast hj
  have h3 : 4 * mesh m < offset m j - offset m i := by
    unfold mesh offset
    field_simp
    linarith
  have h4 : offset m j - offset m i < 1/2 := by
    unfold offset
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h5 : 0 < offset m j - offset m i := lt_trans
    (mul_pos (by norm_num) (mesh_bounds (show 0 < m by omega)).1) h3
  have h := gap_sub (x+offset m j) (x+offset m i)
  rw [add_sub_add_left_eq_sub,gap_half (by rwa [abs_of_pos h5]),abs_of_pos h5] at h
  unfold near at h1 h2
  linarith

lemma offset_sum {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (∑ i ∈ range m, flag (near (offset m i) (mesh m) x)) ≤ 64 * gap x ^ 2 := by
  by_cases h : ∃ i ∈ range m, near (offset m i) (mesh m) x
  · obtain ⟨i,hi,h⟩ := h
    rw [sum_eq_single_of_mem i hi,flag_true h]
    · have h1 := near_cost (offset_good (mem_range.mp hi)) (mesh_bounds hm).2 h
      nlinarith
    intro j hj hne
    apply flag_false
    intro h'
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact offset_disjoint hl (mem_range.mp hi) h' h
    exact offset_disjoint hl (mem_range.mp hj) h h'
  push Not at h
  rw [sum_eq_zero (fun i hi => flag_false (h i hi))]
  positivity

end
end Astra.Square
