import Renyi.OProject

/-! # Aligning a long-step potential with the final integer grid -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
    {R t : ℝ} {c : ℕ → Ω → ℤ} {k o l : ℕ}

def normalized (R : ℝ) (n : ℕ) (Z : Ω → ℤ) (x : Ω) : ℝ := Z x / R^n

def centering (R : ℝ) (n a : ℕ) (I : ℤ) : ℝ := -(R^a * (I/R^n))

def shifted (Z : Ω → ℤ) (I : ℤ) (x : ι → Ω) := I + ∑ i, Z (x i)

lemma scale_eq (hr : 0 < R) (ho : o ≤ l) (k : ℕ) (u : ℝ) :
    (R^l)^k * (R^(o+l)*(u/R^(l*(k+1)))) = R^l * (u/R^(l-o)) := by
  have he : R^o * R^(l-o) = R^l := by rw [← pow_add,Nat.add_sub_of_le ho]
  rw [Nat.mul_succ,pow_add R (l*k),pow_mul,pow_add]
  field_simp
  rw [← he]; ring

omit [Fintype Ω] in
lemma location (hr : 0 < R) (ho : o ≤ l) (Z : Ω → ℤ) (k : ℕ) (I : ℤ)
    (x : ι → Ω) :
    (∑ i, (R^l)^k * stretch R (normalized R (l*(k+1)) Z) (o+l) (x i)) -
      (R^l)^k * centering R (l*(k+1)) (o+l) I =
      R^l * ((shifted Z I x:ℝ)/R^(l-o)) := by
  simp only [stretch,normalized,centering,mul_neg,sub_neg_eq_add,shifted,Int.cast_add,Int.cast_sum,
    scale_eq hr ho]
  rw [add_div,mul_add,sum_div,mul_sum,add_comm]

lemma off_error (P : Law Ω) (hp : P.Full) {B : ℝ} {Y : Ω → ℝ}
    (hc : Tiles B Y c) (hm : (Fintype.card ι:ℝ) = t^2) (ht : 0 < t)
    (x : ι → Ω) (j : ℕ) (z : ℝ) :
    |P.off B t z Y c j x - ((∑ i, B^j*Y (x i))-B^j*z)/t| ≤ 2*t := by
  rw [Law.off,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,div_le_iff₀ ht,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun i _ =>
    P.forecast_near hp hc j (x := x i) rfl)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,hm]; ring

lemma aligned_lens (P : Law Ω) (hp : P.Full) (hr : 0 < R)
    (hm : (Fintype.card ι:ℝ) = t^2) (ht : 0 < t) (hu : R^l/t ≤ 1/2)
    {Z : Ω → ℤ} (hc : Tiles R (normalized R (l*(k+1)) Z) c) (ho : o ≤ l)
    (I : ℤ) (x : ι → Ω) :
    1 ≤ (2+2*t)^2 * lens P (R^l) t (centering R (l*(k+1)) (o+l) I) (R^l/t)
      (stretch R (normalized R (l*(k+1)) Z) (o+l)) (stride c (o+l) l) k
      (project (R^(l-o)) (shifted Z I x)) x := by
  have hh := off_error P hp (stride_tiles hc (o+l) l) hm ht x k (centering R (l*(k+1)) (o+l) I)
  rw [location hr ho Z k I,show ∀ a : ℝ, R^l * a / t = R^l/t * a from fun a => by ring] at hh
  have he := mul_le_mul_of_nonneg_left (project_error (R^(l-o)) (shifted Z I x))
    (show 0 ≤ R^l/t by positivity)
  rw [← abs_of_pos (show 0 < R^l/t by positivity),← abs_mul,abs_of_pos (show 0 < R^l/t by positivity),
    mul_sub,mul_one] at he
  unfold lens
  rw [pot_one,mul_one_div,one_le_div (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp he).1,(abs_le.mp he).2]

end
end Astra.Orders
