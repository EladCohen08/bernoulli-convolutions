import Renyi.SqStein

/-! # Integer codes for nested partitions at a fixed geometric ratio

We refine every cell into an integer number of equal pieces. Rounding
the next branching factor anew keeps the mesh within a factor of two
of the requested resolution at all depths.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} {B : ℝ}

structure Tiles (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) : Prop where
  nest : ∀ j, Reads (c (j+1)) (c j)
  close : ∀ j x, |B^j * Y x - (c j x:ℝ)| ≤ 3
  width : ∀ j x y, c j x = c j y → |B^j * (Y x - Y y)| ≤ 2

private def mesh (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => mesh B j * ⌊B^(j+1)/mesh B j⌋

private lemma mesh_size (hb : 2 ≤ B) (j : ℕ) :
    0 < mesh B j ∧ mesh B j ≤ B^j ∧ B^j ≤ 2 * mesh B j := by
  have h0 : 0 < B := by linarith
  induction j with
  | zero => simp [mesh]
  | succ j ih =>
    let m := mesh B j
    have hm : 0 < m := ih.1
    have ht : 2 * m ≤ B^(j+1) := by
      rw [pow_succ,mul_comm (B^j)]
      exact mul_le_mul hb ih.2.1 hm.le h0.le
    have h1 := (le_div_iff₀ hm).mp (Int.floor_le (B^(j+1)/m))
    have h2 := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one (B^(j+1)/m))
    rw [mesh]
    change 0 < m * _ ∧ m * _ ≤ _ ∧ _ ≤ 2 * (m * _)
    exact ⟨by linarith,by linarith,by linarith⟩

private lemma floor_nested {x y : ℝ} {m : ℤ} (hm : 0 < m)
    (h : ⌊x*m⌋ = ⌊y*m⌋) : ⌊x⌋ = ⌊y⌋ := by
  have le (u v : ℝ) (he : ⌊u*m⌋ = ⌊v*m⌋) : ⌊u⌋ ≤ ⌊v⌋ := by
    apply Int.le_floor.mpr
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < m by exact_mod_cast hm)).mp
    rw [← Int.cast_mul]
    exact Int.le_floor.mp (he ▸ Int.le_floor.mpr (by
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by positivity)) :
        ⌊u⌋ * m ≤ ⌊v*m⌋)
  exact le_antisymm (le x y h) (le y x h.symm)

private lemma floor_separate {x : ℝ} (hx : 1 ≤ x) {a b : ℤ}
    (h : ⌊(a:ℝ)*x⌋ = ⌊(b:ℝ)*x⌋) : a = b := by
  have le (i j : ℤ) (he : ⌊(i:ℝ)*x⌋ = ⌊(j:ℝ)*x⌋) : i ≤ j := by
    by_contra! hlt
    have h1 := Int.floor_le ((j:ℝ)*x)
    have h2 := Int.lt_floor_add_one ((i:ℝ)*x)
    rw [he] at h2
    have h3 : (j:ℝ)+1 ≤ i := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith
  exact le_antisymm (le a b h) (le b a h.symm)

theorem tiles_exist (hb : 2 ≤ B) (Y : Ω → ℝ) : ∃ c, Tiles B Y c := by
  let d := fun j x => ⌊mesh B j * Y x⌋
  let r := fun j => B^j / mesh B j
  let c := fun j x => ⌊(d j x:ℝ) * r j⌋
  have hr (j) : 1 ≤ r j ∧ r j ≤ 2 := by
    obtain ⟨hp,h1,h2⟩ := mesh_size hb j
    exact ⟨(one_le_div hp).mpr h1,(div_le_iff₀ hp).mpr h2⟩
  have hd (j) (x y : Ω) (h : c j x = c j y) : d j x = d j y :=
    floor_separate (hr j).1 h
  have he (j) (x : Ω) : 0 ≤ B^j * Y x - (d j x:ℝ)*r j ∧
      B^j * Y x - (d j x:ℝ)*r j ≤ 2 := by
    have h0 : 0 ≤ r j := le_trans zero_le_one (hr j).1
    have e : mesh B j * Y x * r j = B^j * Y x := by
      unfold r; have := (mesh_size hb j).1
      field_simp
    have h1 : (d j x:ℝ) ≤ mesh B j * Y x := Int.floor_le _
    have h2 : mesh B j * Y x < (d j x:ℝ)+1 := Int.lt_floor_add_one _
    constructor <;> linarith [mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_right h2.le h0,(hr j).2]
  refine ⟨c,fun j x y h => ?_,fun j x => ?_,fun j x y h => ?_⟩
  · have e := hd (j+1) x y h
    let m := ⌊B^(j+1)/mesh B j⌋
    have hp : 0 < mesh B j * (m:ℝ) := (mesh_size hb (j+1)).1
    have hm : 0 < m := by exact_mod_cast pos_of_mul_pos_right hp (mesh_size hb j).1.le
    have h1 : d j x = d j y := by
      apply floor_nested hm
      simpa only [d,mesh,m,mul_right_comm (mesh B j) (m:ℝ)] using e
    simp [c,h1]
  · have h1 : (c j x:ℝ) ≤ (d j x:ℝ) * r j := Int.floor_le _
    have h2 : (d j x:ℝ) * r j < (c j x:ℝ)+1 := Int.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith [(he j x).1,(he j x).2]
  · have h1 := he j x
    rw [hd j x y h] at h1
    rw [mul_sub,abs_le]; constructor <;> linarith [(he j y).1,(he j y).2]

end
end Astra.Square
