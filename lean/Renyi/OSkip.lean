import Renyi.OVariance

/-! # Comparing long and short conditional increments -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} {R : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ} {l : ℕ}

def stretch (R : ℝ) (Y : Ω → ℝ) (a : ℕ) (x : Ω) := R^a*Y x
def stride (c : ℕ → Ω → ℤ) (a l j : ℕ) := c (a+l*j)

lemma tile_reads (hc : Tiles R Y c) {i j : ℕ} (hi : i ≤ j) : Reads (c j) (c i) := by
  induction hi with
  | refl => exact fun _ _ h => h
  | @step j _ ih => exact fun x y h => ih x y (hc.nest j x y h)

lemma stretch_eq (R : ℝ) (Y : Ω → ℝ) (a l j : ℕ) (x : Ω) :
    (R^l)^j * stretch R Y a x = R^(a+l*j) * Y x := by
  rw [stretch,pow_add,pow_mul]; ring

lemma stride_tiles (hc : Tiles R Y c) (a l : ℕ) : Tiles (R^l) (stretch R Y a) (stride c a l) := by
  refine ⟨fun j => tile_reads hc (by rw [Nat.mul_succ]; omega),fun j x => ?_,fun j x y h => ?_⟩
  · rw [stretch_eq]; exact hc.close _ x
  rw [mul_sub,stretch_eq,stretch_eq,← mul_sub]
  exact hc.width _ _ _ h

variable [Fintype Ω] (P : Law Ω)

lemma submove (hp : P.Full) (hr : 0 < R) (hc : Tiles R Y c) (hl : 0 < l)
    (a j : ℕ) (x : Ω) :
    (P.given (c (a+l*j+1)) x).E (P.move (R^l) (stretch R Y a) (stride c a l) j) =
      P.move R Y c (a+l*j) x := by
  let i := a+l*j
  have hs : Reads (c (a+l*(j+1))) (c (i+1)) :=
    tile_reads hc (by unfold i; rw [Nat.mul_succ]; omega)
  have he (y) : P.move (R^l) (stretch R Y a) (stride c a l) j y =
      (P.given (c (a+l*(j+1))) y).E (fun z => R^i * Y z) - P.forecast R Y c i y := by
    rw [Law.move_eq _ (pow_pos hr l)]
    simp only [Law.forecast,stride,stretch_eq,i]
  have hh : (P.given (c (i+1)) x).E (P.forecast R Y c i) = P.forecast R Y c i x :=
    (P.given_cong hp (g := fun _ => P.forecast R Y c i x)
      (fun y hy => P.forecast_reads _ _ _ (hc.nest _ y x hy))).trans (Law.const ..)
  rw [funext he,Law.sub,P.given_again hp hs,hh]
  exact (P.move_eq hr _ _ _ x).symm

lemma subvariance (hp : P.Full) (hr : 0 < R) (hc : Tiles R Y c) (hl : 0 < l)
    (a j : ℕ) (x : Ω) :
    P.vari R Y c (a+l*j) x ≤ P.vari (R^l) (stretch R Y a) (stride c a l) j x := by
  let i := a+l*j
  let f := P.move (R^l) (stretch R Y a) (stride c a l) j
  calc
    _ ≤ (P.given (c i) x).E (fun y => (P.given (c (i+1)) y).E (fun z => f z ^ 2)) := by
      apply Law.mono
      intro y
      rw [← submove P hp hr hc hl a j y]
      exact Law.sq_mean ..
    _ = _ := P.given_again hp (hc.nest i) x _

lemma sum_stride (f : ℕ → ℝ) (l k : ℕ) :
    ∑ i ∈ range (l*k), f i = ∑ o ∈ range l, ∑ j ∈ range k, f (o+l*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib,add_comm (l*k)]

end
end Astra.Orders
