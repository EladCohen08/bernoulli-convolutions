import Renyi.OYoung

/-! # Low binary digits of signed integers -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

def bits (n : ℕ) := Ico (0:ℤ) (2^n)
def low (n : ℕ) (x : ℤ) := x % (2^n)
def tail (n : ℕ) (x : ℤ) := x / (2^n)
def join (n : ℕ) (r s : ℤ) := r + 2^n*s

variable {m n k : ℕ} {x y r s : ℤ}

lemma low_mem (n : ℕ) (x : ℤ) : low n x ∈ bits n := by
  rw [bits,mem_Ico]
  exact ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

lemma low_eq (hx : x ∈ bits n) : low n x = x :=
  Int.emod_eq_of_lt (mem_Ico.mp hx).1 (mem_Ico.mp hx).2

lemma card_bits (n : ℕ) : (bits n).card = 2^n := by
  rw [bits,Int.card_Ico,sub_zero]
  norm_cast

lemma exp_bits (n : ℕ) : exp (log 2*n) = 2^n := by
  rw [mul_comm,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]

lemma low_low (h : m ≤ n) (x : ℤ) : low m (low n x) = low m x :=
  Int.emod_emod_of_dvd _ (pow_dvd_pow _ h)

lemma low_of (h : m ≤ n) (he : low n x = low n y) : low m x = low m y := by
  rw [← low_low h x,he,low_low h]

lemma low_mul (h : low n x = low n y) (a : ℤ) : low n (a*x) = low n (a*y) :=
  Int.ModEq.mul_left a h

lemma low_add (h : low n x = low n y) (e : low n r = low n s) :
    low n (x+r) = low n (y+s) := Int.ModEq.add h e

lemma low_iff : low n x = low n y ↔ (2:ℤ)^n ∣ y - x := Int.modEq_iff_dvd

lemma split_int (n : ℕ) (x : ℤ) : join n (low n x) (tail n x) = x :=
  Int.emod_add_mul_ediv x _

lemma low_join (hr : r ∈ bits n) (y : ℤ) : low n (join n r y) = r := by
  rw [show low n (join n r y) = low n r by
    rw [low_iff,join,show r - (r + 2^n*y) = 2^n*(-y) by ring]
    exact dvd_mul_right ..,low_eq hr]

lemma tail_join (hr : r ∈ bits n) (y : ℤ) : tail n (join n r y) = y := by
  exact ((Int.ediv_emod_unique (a := join n r y) (r := r) (by positivity : (0:ℤ)<2^n)).mpr
    ⟨rfl,mem_Ico.mp hr⟩).1

lemma join_mem (hr : r ∈ bits n) (hs : s ∈ bits m) : join n r s ∈ bits (n+m) := by
  rw [bits,mem_Ico,join,pow_add]
  obtain ⟨hr1,hr2⟩ := mem_Ico.mp hr
  obtain ⟨hs1,hs2⟩ := mem_Ico.mp hs
  have := mul_le_mul_of_nonneg_left (show s+1 ≤ 2^m by omega) (by positivity : (0:ℤ) ≤ 2^n)
  constructor
  · positivity
  linarith

lemma low_split (n m : ℕ) (x : ℤ) :
    low (n+m) x = join n (low n x) (low m (tail n x)) := by
  have h := join_mem (low_mem n x) (low_mem m (tail n x))
  conv => rhs; rw [← low_eq h]
  rw [low_iff,pow_add]
  have he : (2:ℤ)^m ∣ low m (tail n x) - tail n x :=
    low_iff.mp (low_low le_rfl _).symm
  refine (mul_dvd_mul_left (2^n) he).trans (dvd_of_eq ?_)
  have hx := split_int n x
  unfold join at *
  linarith

lemma tail_mem (hx : x ∈ bits (n+m)) : tail n x ∈ bits m := by
  have he := low_split n m x
  rw [low_eq hx] at he
  rw [he,tail_join (low_mem ..)]
  exact low_mem ..

lemma low_step (he : low n x = low n y) :
    low (n+m) x = low (n+m) y ↔ low m (tail n x) = low m (tail n y) := by
  rw [low_split,low_split,he]
  constructor
  · intro e
    simpa only [tail_join (low_mem n y)] using congrArg (tail n) e
  exact fun e => by rw [e]

lemma split_sum {M : Type*} [AddCommMonoid M] (n m : ℕ) (f : ℤ → M) :
    ∑ i ∈ bits (n+m), f i = ∑ r ∈ bits n, ∑ s ∈ bits m, f (join n r s) := by
  rw [← sum_product (f := fun p : ℤ × ℤ => f (join n p.1 p.2))]
  symm
  exact sum_bij' (fun p _ => join n p.1 p.2) (fun x _ => (low n x,tail n x))
    (fun _ h => join_mem (mem_product.mp h).1 (mem_product.mp h).2)
    (fun x hx => mem_product.mpr ⟨low_mem _ x,tail_mem hx⟩)
    (fun p h => Prod.ext (low_join (mem_product.mp h).1 _) (tail_join (mem_product.mp h).1 _))
    (fun x _ => split_int n x) (fun _ _ => rfl)

end
end Astra.Dyad
