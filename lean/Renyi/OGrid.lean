import Renyi.ORows

/-! # Prefix observations on the natural geometric grid -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet Word val letters)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

def amp (β : ℝ) := (1-β⁻¹)/512
def block (β : ℝ) (n : ℕ) (x : Word α n) := amp β * val A n β⁻¹ x
def tip (β : ℝ) (n : ℕ) (x : Word α n) := β^n * block A β n x
def bin (β : ℝ) (n : ℕ) (x : Word α n) := ⌊tip A β n x⌋
def coarse (β q : ℝ) (n : ℕ) := en (wordLaw A n) (bin A β n) q
def near (β : ℝ) (n : ℕ) (i : ℤ) :=
  (wordLaw A n).pr (fun x => |tip A β n x - i| ≤ 4)

lemma amp_pos (hb : 1 < β) : 0 < amp β :=
  div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)) (by norm_num)

lemma block_bound (hb : 1 < β) (n : ℕ) (x : Word α n) :
    |block A β n x| ≤ 1/512 := by
  have hl : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  have hx : 0 ≤ val A n β⁻¹ x :=
    sum_nonneg fun i _ => mul_nonneg (pow_pos hl _).le (A.lo _)
  have hy : val A n β⁻¹ x ≤ ∑ i ∈ range n, β⁻¹ ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (pow_pos hl _).le (A.hi _)
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hl.le hu
  rw [Nat.Ico_zero_eq_range,pow_zero] at hg
  rw [block,abs_mul,abs_of_pos (amp_pos hb),abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left (hy.trans hg) (amp_pos hb).le).trans_eq ?_
  unfold amp
  have := sub_pos.mpr hu
  field_simp

lemma bin_error (β : ℝ) (n : ℕ) (x : Word α n) :
    |tip A β n x - bin A β n x| ≤ 1 := by
  rw [bin,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (tip A β n x)]

lemma near_budget (β : ℝ) (hq : 1 < q) (n : ℕ) :
    Budget q (near A β n) ((11:ℝ)^q * coarse A β q n) := by
  have h := thicken_flag (wordLaw A n) (bin A β n)
    (fun i x => |tip A β n x - i| ≤ 4) hq 5 (by
      intro i x hx
      have he := abs_le.mp (bin_error A β n x)
      have hh : |(bin A β n x:ℝ)-i| ≤ 5 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
      exact_mod_cast hh)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*5+1 = 11 by norm_num] at h
  exact h

lemma near_nn (β : ℝ) (n : ℕ) (i : ℤ) : 0 ≤ near A β n i :=
  Law.nonneg _ fun _ => flag_nonneg _

lemma near_one (β : ℝ) (n : ℕ) (i : ℤ) : near A β n i ≤ 1 :=
  Law.le _ fun _ => flag_one _

lemma append_E (m n : ℕ) (f : Word α (m+n) → ℝ) :
    (wordLaw A (m+n)).E f =
    (wordLaw A m).E (fun x => (wordLaw A n).E fun y => f (Fin.append x y)) := by
  have he (k : ℕ) (x : Word α k) : (wordLaw A k).w x = (letters A k).wt x := rfl
  unfold Law.E
  rw [← (Fin.appendEquiv (α := α) m n).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,he,Many.append_wt,mul_sum,mul_assoc]

lemma append_tip (hb : 1 < β) {m n : ℕ} (x : Word α m) (y : Word α n) :
    tip A β (m+n) (Fin.append x y) = β^n * tip A β m x + tip A β n y := by
  simp only [tip,block,Many.append_value,pow_add,inv_pow]
  have hp : 0 < β := by linarith
  field_simp

lemma exact_en (l q : ℝ) (n : ℕ) :
    en (wordLaw A n) (val A n l) q = Renyi.Z A l q n := by
  have he (j) : hist (wordLaw A n) (val A n l) j = Renyi.weight A l n j := by
    simp only [hist,Law.pr,Law.E,flag,mul_ite,mul_one,mul_zero]
    rfl
  unfold en
  simp_rw [he]
  rfl

lemma coarse_exact (β : ℝ) (hq : 1 < q) (n : ℕ) :
    Renyi.Z A β⁻¹ q n ≤ coarse A β q n := by
  rw [← exact_en]
  exact en_refine _ (fun _ _ e => by simp only [bin,tip,block,e]) hq

lemma coarse_pos (β q : ℝ) (n : ℕ) : 0 < coarse A β q n := en_pos ..

end
end Astra.Orders
