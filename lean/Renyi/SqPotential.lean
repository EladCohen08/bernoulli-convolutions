import Renyi.SqLattice
import Mathlib.Analysis.PSeries

/-! # Bounding a triangular trigonometric kernel by a summable potential -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def wire := ∑' i : ℤ, pot 1 i

lemma summable_pot : Summable (fun i : ℤ => pot 1 i) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by decide))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [pot_one,abs_of_nonneg,add_comm] using h

lemma wire_ge : 1 ≤ wire := by
  simpa [wire,pot] using summable_pot.le_tsum 0 (fun i _ => (pot_pos one_pos i).le)

lemma kernel_envelope {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ 1) :
    kernel (32*spanSize R) x ≤ (10240 * R^2) * pot 1 (8*R*x) := by
  let m := 32*spanSize R
  have hm : (m:ℝ) ≤ 64 * R := by
    unfold m; push_cast
    linarith [span_le hR]
  have huh := (kernel_le m x).trans (pow_le_pow_left₀ (by positivity) hm 2)
  have hd : (1+|8*R*x|)^2 ≤ 2 + 128*R^2*x^2 := by
    nlinarith [sq_abs (8*R*x),sq_nonneg (1-|8*R*x|)]
  rw [pot_one,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd (kernel_nonneg m x)).trans (by
    linarith only [huh,mul_le_mul_of_nonneg_right (kernel_decay m hx) (sq_nonneg R)])

variable {Ω : Type} [Fintype Ω]
namespace Law
variable (P : Law Ω)

def closeMass (F X : Ω → ℝ) (R z : ℝ) :=
  P.E (fun x => F x * flag (R * |X x-z| ≤ 1/8))
def Small (F X : Ω → ℝ) (R p : ℝ) :=
  ∀ z, P.closeMass F X R z ≤ p

variable {R p : ℝ} {F X : Ω → ℝ}

lemma near_floor (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x)
    (hs : P.Small F X R p) (i : ℤ) :
    P.E (fun x => F x * flag (⌊8*R*X x⌋ = i)) ≤ p := by
  have h0 : 0 < R := by linarith
  refine (P.mono ?_).trans (hs (i/(8*R)))
  intro x
  apply mul_le_mul_of_nonneg_left _ (hf x)
  apply flag_mono
  intro he
  have h1 := Int.floor_le (8*R*X x)
  have h2 := Int.lt_floor_add_one (8*R*X x)
  rw [he] at h1 h2
  have e : 8*R*|X x - i/(8*R)| ≤ 1 := by
    nth_rw 1 [← abs_of_pos (show 0 < 8*R by positivity)]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (by positivity)]
    rw [abs_le]; constructor <;> linarith
  linarith

lemma pot_average (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x)
    (hp : 0 ≤ p) (hs : P.Small F X R p) :
    P.E (fun x => F x * pot 1 (8*R*X x)) ≤ 4 * p * wire := by
  let c := fun x => ⌊8*R*X x⌋
  let s := univ.image c
  have h1 (x : Ω) : F x * pot 1 (8*R*X x) ≤
      ∑ i ∈ s, (F x * flag (c x = i)) * (4*pot 1 i) := by
    have he : |8*R*X x-(c x:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [show 8*R*X x < (c x:ℝ)+1 from Int.lt_floor_add_one _]
    refine le_trans ?_ (single_le_sum (s := s)
      (f := fun i => F x * flag (c x = i) * (4*pot 1 i))
      (fun i _ => mul_nonneg (mul_nonneg (hf _) (flag_nonneg _))
        (mul_nonneg (by norm_num) (pot_pos one_pos _).le)) (mem_image_of_mem c (mem_univ x)))
    rw [flag_true rfl,mul_one]
    exact mul_le_mul_of_nonneg_left (pot_near one_pos he) (hf x)
  apply (P.mono h1).trans
  rw [P.sumE s (fun i x => F x * flag (c x = i) * (4*pot 1 i))]
  have h2 : ∑ i ∈ s, pot 1 i ≤ wire := summable_pot.sum_le_tsum _ (fun _ _ => (pot_pos one_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*p))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [P.mul']
  linarith only [mul_le_mul_of_nonneg_right (P.near_floor hR hf hs i) (pot_pos one_pos i).le]

end Law
end
end Astra.Square
