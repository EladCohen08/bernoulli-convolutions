import Renyi.OEnergy

/-! # Averaging rows with bounded energy and bounded overlap -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω I : Type} {q a b D : ℝ} {f : I → ℝ} {s : Finset Ω}

lemma blend (hq : 1 ≤ q) {w : Ω → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {K : Ω → I → ℝ} (hk : ∀ x ∈ s, ∀ i, 0 ≤ K x i) (ha : ∀ x ∈ s, Budget q (K x) a) :
    Budget q (fun i => ∑ x ∈ s, w x * K x i) ((∑ x ∈ s, w x)^q*a) := by
  let T := ∑ x ∈ s, w x
  rcases (sum_nonneg hw).eq_or_lt with ht|ht
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp ht.symm
    have he (i) : ∑ x ∈ s, w x * K x i = 0 := sum_eq_zero fun x hx => by rw [hz x hx,zero_mul]
    intro t
    simp only [he,← ht,Real.zero_rpow (zero_lt_one.trans_le hq).ne',sum_const_zero,zero_mul,
      le_refl]
  let r := fun x => w x / T
  have hr (x) (hx : x ∈ s) : 0 ≤ r x := div_nonneg (hw x hx) ht.le
  have hr1 : ∑ x ∈ s, r x = 1 := by unfold r; rw [← sum_div,div_self ht.ne']
  have he (i) : ∑ x ∈ s, w x*K x i = T * (∑ x ∈ s, r x*K x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne']
  intro t
  simp_rw [he]
  have h0 (i) : 0 ≤ ∑ x ∈ s, r x*K x i :=
    sum_nonneg fun x hx => mul_nonneg (hr _ hx) (hk _ hx _)
  have ht' : 0 ≤ T := ht.le
  simp only [Real.mul_rpow ht' (h0 _),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ht.le _)
  refine (sum_le_sum (fun i _ => Real.rpow_arith_mean_le_arith_mean_rpow s r
    (fun x => K x i) hr hr1 (fun x hx => hk x hx i) hq)).trans ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (ha x hx t)
    (hr x hx))).trans_eq (by rw [← sum_mul,hr1,one_mul])

lemma collect (hq : 1 ≤ q) {u : Ω → I → ℝ} (hu : ∀ x ∈ s, ∀ i, 0 ≤ u x i)
    (hd : 0 ≤ D) (ho : ∀ i, ((s.filter (fun x => u x i ≠ 0)).card:ℝ) ≤ D)
    {v : Ω → ℝ} (ha : ∀ x ∈ s, Budget q (u x) (v x)) :
    Budget q (fun i => ∑ x ∈ s, u x i) (D^(q-1)*∑ x ∈ s, v x) := by
  intro t
  have h (i) : (∑ x ∈ s, u x i)^q ≤ D^(q-1)*(∑ x ∈ s, (u x i)^q) := by
    let B := s.filter (fun x => u x i ≠ 0)
    have hh : B ⊆ s := filter_subset _ _
    have he : ∑ x ∈ B, u x i = ∑ x ∈ s, u x i :=
      sum_subset hh fun x hx hn => by simpa [B,hx] using hn
    rw [← he]
    refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg B hq
      (fun x hx => hu x (hh hx) i)).trans ?_
    exact mul_le_mul (rpow_le_rpow (by positivity) (ho i) (sub_nonneg.mpr hq))
      (sum_le_sum_of_subset_of_nonneg hh (fun x hx _ => rpow_nonneg (hu _ hx _) _))
      (sum_nonneg fun x hx => rpow_nonneg (hu _ (hh hx) _) _) (rpow_nonneg hd _)
  apply (sum_le_sum fun i _ => h i).trans
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ha x hx t) (rpow_nonneg hd _)

lemma neighbors {R z : ℝ} {t : Finset ℤ} (hr : 0 ≤ R)
    (h : ∀ i ∈ t, |(i:ℝ)-z| ≤ R) : (t.card:ℝ) ≤ 2*R+1 := by
  have hh : t ⊆ Icc ⌈z-R⌉ ⌊z+R⌋ := by
    intro x hx
    rw [mem_Icc,Int.ceil_le,Int.le_floor]
    constructor <;> linarith [(abs_le.mp (h x hx)).1,(abs_le.mp (h x hx)).2]
  apply (Nat.cast_le.mpr (card_le_card hh)).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_eq_max,Int.cast_max]
  push_cast
  apply max_le
  · linarith [Int.floor_le (z+R),Int.le_ceil (z-R)]
  linarith

end
end Astra.Orders
