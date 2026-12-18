import Renyi.SqTiles

/-! # Conditional means and visible increments of a tiled variable -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A D : Type} [Fintype Ω]
namespace Law
variable (P : Law Ω)

lemma given_again (hp : P.Full) {c : Ω → A} {d : Ω → D} (hd : Reads d c)
    (x : Ω) (g : Ω → ℝ) :
    (P.given c x).E (fun y => (P.given d y).E g) = (P.given c x).E g := by
  let f := fun y => flag (c y = c x) / P.cell c x
  have hf : Reads d f := fun y z h => by simp [f,hd y z h]
  have hh (v : Ω → ℝ) : (P.given c x).E v = P.E (fun y => f y * v y) := by
    apply sum_congr rfl
    intro y _
    rw [given_w _ hp]
    by_cases hy : c y = c x <;> simp [f,hy]; ring
  rw [hh,P.tower_mul hp hf,← hh]

lemma given_bound (hp : P.Full) {c : Ω → A} {x : Ω} {f : Ω → ℝ} {a : ℝ}
    (h : ∀ y, c y = c x → |f y| ≤ a) : |(P.given c x).E f| ≤ a := by
  have hu := P.given_mono hp (c := c) (x := x) (f := f) (g := fun _ => a)
    fun y hy => (abs_le.mp (h y hy)).2
  have hl := P.given_mono hp (c := c) (x := x) (f := fun _ => -a) (g := f)
    fun y hy => (abs_le.mp (h y hy)).1
  rw [const] at hu hl
  exact abs_le.mpr ⟨hl,hu⟩

def forecast (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  (P.given (c j) x).E (fun y => B^j * Y y)
def move (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  P.forecast B Y c (j+1) x / B - P.forecast B Y c j x
def vari (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  (P.given (c j) x).E (fun y => P.move B Y c j y ^ 2)
def poor (B b : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :=
  flag (P.vari B Y c j x < 1/b^4)

variable {B b : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}
lemma forecast_reads (j : ℕ) : Reads (c j) (P.forecast B Y c j) := by
  intro x y h
  rw [forecast,forecast,P.given_congr h]

lemma poor_reads (j : ℕ) : Reads (c j) (P.poor B b Y c j) := by
  intro x y h
  unfold poor vari
  rw [P.given_congr h]

lemma move_reads (ht : Tiles B Y c) (j : ℕ) : Reads (c (j+1)) (P.move B Y c j) := by
  intro x y h
  unfold move
  rw [P.forecast_reads _ _ _ h,P.forecast_reads _ _ _ (ht.nest j x y h)]

lemma forecast_close (hp : P.Full) (ht : Tiles B Y c) (j : ℕ) (x : Ω) :
    |P.forecast B Y c j x - (c j x:ℝ)| ≤ 3 := by
  rw [forecast,← (P.given _ _).const (c j x:ℝ),← sub]
  exact P.given_bound hp fun y hy => by rw [← hy]; exact ht.close j y

lemma forecast_near (hp : P.Full) (ht : Tiles B Y c) (j : ℕ) {x y : Ω} (he : c j y = c j x) :
    |P.forecast B Y c j x - B^j * Y y| ≤ 2 := by
  rw [forecast,← (P.given _ _).const (B^j * Y y),← sub]
  exact P.given_bound hp fun z hz => by rw [← mul_sub]; exact ht.width j z y (hz.trans he.symm)

lemma move_eq (hb : 0 < B) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :
    P.move B Y c j x = (P.given (c (j+1)) x).E (fun y => B^j * Y y) -
      P.forecast B Y c j x := by
  rw [move,forecast,← div]
  congr 1
  exact Law.cong _ fun y => by rw [pow_succ]; field_simp

lemma move_bound (hp : P.Full) (hb : 0 < B) (ht : Tiles B Y c) (j : ℕ) (x : Ω) :
    |P.move B Y c j x| ≤ 2 := by
  rw [move_eq _ hb,abs_sub_comm,← (P.given (c (j+1)) x).const (P.forecast B Y c j x),← sub]
  exact P.given_bound hp fun y hy => P.forecast_near hp ht j (ht.nest j y x hy)

lemma move_center (hp : P.Full) (hb : 0 < B) (ht : Tiles B Y c) (j : ℕ) (x : Ω) :
    (P.given (c j) x).E (P.move B Y c j) = 0 := by
  have h := P.given_cong hp (c := c j) (x := x) fun y hy => P.forecast_reads
    (B := B) (Y := Y) j y x hy
  rw [const] at h
  rw [show P.move B Y c j = _ from funext (P.move_eq hb Y c j),sub,h,
    P.given_again hp (ht.nest j)]
  exact sub_self _

lemma vari_max (hp : P.Full) (hb : 0 < B) (ht : Tiles B Y c) (j : ℕ) (x : Ω) :
    P.vari B Y c j x ≤ 4 := by
  exact Law.le _ fun y => by
    have h := P.move_bound hp hb ht j y
    nlinarith [sq_abs (P.move B Y c j y),abs_nonneg (P.move B Y c j y)]

lemma vari_min (b : ℝ) (B : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : Ω) :
    (1-P.poor B b Y c j x)/b^4 ≤ P.vari B Y c j x := by
  by_cases h : P.vari B Y c j x < 1/b^4
  · rw [poor,flag_true h,sub_self,zero_div]
    exact Law.nonneg _ fun _ => sq_nonneg _
  rw [poor,flag_false h,sub_zero]
  exact le_of_not_gt h

end Law
end
end Astra.Square
