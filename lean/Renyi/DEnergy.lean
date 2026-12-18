import Renyi.DCarry

/-! # Power sums along the fibres -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Family
variable (W : Family) {n m : ℕ} {r : ℤ} {q u δ : ℝ}

lemma blur_mass_nn {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ) (m : ℕ) (v : ℤ) :
    0 ≤ blur P X (W.mass m) v := P.nonneg fun _ => W.mass_nn ..

lemma jensen {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ) (m : ℕ) (hq : 1 < q) :
    ∑ i ∈ bits m, blur P X (W.mass m) i ^ q ≤ powerSum W.mass q m := by
  have h (i : ℤ) : blur P X (W.mass m) i ^ q ≤ P.E (fun x => W.mass m (i-X x) ^ q) :=
    rpow_arith_mean_le_arith_mean_rpow univ P.w (fun x => W.mass m (i-X x))
      (fun x _ => P.pos x) P.total (fun _ _ => W.mass_nn ..) hq.le
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← P.sumE]
  apply P.le
  intro x
  simpa only [pow_zero,one_mul,powerSum] using
    reindex m 0 (X x) (F := fun i => W.mass m i^q)
      (fun i => rpow_nonneg (W.mass_nn ..) _) (fun i => by rw [W.period])

def row (q : ℝ) (n m : ℕ) (r : ℤ) :=
  ∑ s ∈ bits m, W.mass (n+m) (join n r s) ^ q

lemma row_le (hq : 1 < q) (h : 0 < W.mass n r) (m : ℕ) :
    W.row q n m r ≤ W.D^q * W.mass n r^q *
      ∑ i ∈ bits m, blur (W.onFibre h) (W.shift n r) (W.mass m) i ^ q := by
  let P := W.onFibre h
  let X := W.shift n r
  let F := fun i => blur P X (W.mass m) i ^ q
  have he (i : ℤ) : F (low m i) = F i := by
    unfold F blur
    congr 1
    apply P.cong
    intro x
    have hi : low m (low m i-X x) = low m (i-X x) := by
      rw [low_iff,sub_sub_sub_cancel_right]
      exact low_iff.mp (low_low le_rfl i)
    rw [← W.period m (low m i-X x),hi,W.period]
  have ht := reindex m n 0 (F := F)
    (fun i => rpow_nonneg (W.blur_mass_nn ..) q) he
  simp only [sub_zero] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (rpow_nonneg W.D_pos.le _) (rpow_nonneg h.le _)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine (rpow_le_rpow (W.mass_nn ..) (W.conditional h m i) (by linarith : 0 ≤ q)).trans_eq ?_
  rw [mul_rpow (mul_pos W.D_pos h).le (W.blur_mass_nn ..),mul_rpow W.D_pos.le h.le]

lemma row_crude (hq : 1 < q) (n m : ℕ) (r : ℤ) :
    W.row q n m r ≤ W.D^q * W.mass n r^q * powerSum W.mass q m := by
  rcases (W.mass_nn n r).eq_or_lt with h|h
  · have he (s : ℤ) : W.mass (n+m) (join n r s) = 0 := by
      exact le_antisymm ((W.branch_max n m r s).trans_eq (by rw [← h,mul_zero])) (W.mass_nn ..)
    simp only [row,he,← h,zero_rpow (by linarith : q ≠ 0),sum_const_zero,mul_zero,zero_mul,le_refl]
  exact (W.row_le hq h m).trans (mul_le_mul_of_nonneg_left (W.jensen _ _ m hq)
    (mul_nonneg (rpow_nonneg W.D_pos.le _) (rpow_nonneg h.le _)))

lemma row_strict (hq : 1 < q) (hs : Strong W.mass q δ u m)
    (hw : (3:ℝ)*3^n ≤ 2^m/2) (hr : r ∈ bits n) (h : exp (δ*m) ≤ W.mass n r) :
    W.row q n m r ≤ W.D^q * W.mass n r^q * ((3:ℝ)^q * (powerSum W.mass q m * exp (-u*m))) := by
  have hp := (exp_pos _).trans_le h
  exact (W.row_le hq hp m).trans (mul_le_mul_of_nonneg_left
    (fold_budget _ _ W.mass_nn W.period hq hs (W.onFibre_full hp)
      (fun i => (W.shift_width hr i).trans hw) (W.shift_atom h))
    (mul_nonneg (rpow_nonneg W.D_pos.le _) (rpow_nonneg hp.le _)))

lemma energy_submul (hq : 1 < q) (n m : ℕ) :
    powerSum W.mass q (n+m) ≤ W.D^q * (powerSum W.mass q n * powerSum W.mass q m) := by
  rw [powerSum,split_sum]
  refine (sum_le_sum fun i _ => W.row_crude hq n m i).trans_eq ?_
  rw [← sum_mul,← mul_sum,mul_assoc]; rfl

lemma energy_top (_hq : 1 < q) (n : ℕ) : (W.top n)^q ≤ powerSum W.mass q n := by
  obtain ⟨r,hr,he⟩ := W.attain n
  rw [he]
  exact single_le_sum (f := fun i => W.mass n i^q) (fun _ _ => rpow_nonneg (W.mass_nn ..) _) hr

lemma energy_ge (hq : 1 < q) (n : ℕ) : 1 ≤ powerSum W.mass q n :=
  (one_le_rpow (W.top_ge n) (by linarith : 0 ≤ q)).trans (W.energy_top hq n)

end Family

end
end Astra.Dyad
