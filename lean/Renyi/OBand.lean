import Renyi.OGrid

/-! # Uniform estimates for nearby child cells -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet Word)
noncomputable section
variable {α Ω : Type} [Fintype α] [Fintype Ω] {q β : ℝ}

def band (P : Law Ω) (X : Ω → ℝ) (z : ℝ) (i : ℤ) :=
  P.pr (fun x => |z + X x - i| ≤ 4)

lemma band_nn (P : Law Ω) (X : Ω → ℝ) (z : ℝ) (i : ℤ) : 0 ≤ band P X z i :=
  P.nonneg fun _ => flag_nonneg _

lemma band_sum (P : Law Ω) (X : Ω → ℝ) (z : ℝ) (s : Finset ℤ) :
    ∑ i ∈ s, band P X z i ≤ 9 := by
  unfold band Law.pr
  rw [← P.sumE]
  apply P.le
  intro x
  let t := s.filter fun i : ℤ => |z + X x - (i:ℝ)| ≤ 4
  have he : ∑ i ∈ s, flag (|z + X x - i| ≤ 4) = (t.card:ℝ) := by
    simp [flag,t]
  rw [he]
  have hh := neighbors (t := t) (z := z + X x) (by norm_num : (0:ℝ) ≤ 4)
    (fun i hi => by rw [abs_sub_comm]; exact (mem_filter.mp hi).2)
  linarith

lemma band_budget (P : Law Ω) (X : Ω → ℝ) (z : ℝ) (hq : 1 < q) :
    Budget q (band P X z) ((13:ℝ)^q * en P (fun x => ⌊X x⌋) q) := by
  let c := fun x => ⌊X x⌋
  have hh := (en_budget P c (show 0 < q by linarith)).reindex
    (c := fun i => i-⌊z⌋) (fun _ _ h => sub_left_inj.mp h)
  have h1 : (13:ℝ) = 2*((6:ℕ):ℝ)+1 := by norm_num
  rw [h1]
  refine thicken hq hh (fun _ => hist_nn P c _) (band_nn P X z) 6 fun i => ?_
  unfold hist band Law.pr
  rw [← P.sumE]
  apply P.mono
  intro x
  by_cases hx : |z+X x-i| ≤ 4
  · let j := c x + ⌊z⌋ - i
    have he : |(j:ℝ)| ≤ 6 := by
      unfold j c
      push_cast
      rw [abs_le]
      constructor <;> linarith [Int.floor_le z,Int.floor_le (X x),Int.lt_floor_add_one z,
        Int.lt_floor_add_one (X x),(abs_le.mp hx).1,(abs_le.mp hx).2]
    have hi : j ∈ Icc (-((6:ℕ):ℤ)) ((6:ℕ):ℤ) :=
      mem_Icc.mpr (abs_le.mp (by exact_mod_cast he))
    refine le_trans ?_ (single_le_sum (f := fun k => flag (c x = i+k-⌊z⌋)) (fun _ _ =>
      flag_nonneg _) hi)
    rw [flag_true hx,flag_true (show c x = i+j-⌊z⌋ by unfold j; ring)]
  rw [flag_false hx]
  exact sum_nonneg fun _ _ => flag_nonneg _

variable (A : Alphabet α)

lemma band_loc (hb : 1 < β) (n : ℕ) (z : ℝ) (i : ℤ)
    (h : band (wordLaw A n) (tip A β n) (β^n*z) i ≠ 0) :
    |z - i/β^n| ≤ 4/β^n + 1/512 := by
  have hp := pow_pos (show 0 < β by linarith) n
  by_contra hn
  refine h (((wordLaw A n).cong (g := fun _ => 0) ?_).trans (Law.const ..))
  intro y
  apply flag_false
  intro he
  apply hn
  rw [← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul]
  have hx := abs_le.mp (block_bound A hb n y)
  have hd := abs_le.mp he
  unfold tip at hd
  rw [abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',mul_add,mul_div_cancel₀ _ hp.ne']
  rw [abs_le]
  constructor <;> nlinarith

lemma band_append (hb : 1 < β) (m n : ℕ) (i : ℤ) :
    near A β (m+n) i =
    (wordLaw A m).E (fun x => band (wordLaw A n) (tip A β n) (β^n * tip A β m x) i) := by
  simp only [near,band,Law.pr,append_E A m n,append_tip A hb]

end
end Astra.Orders
