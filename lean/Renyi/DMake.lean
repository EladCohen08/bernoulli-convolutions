import Renyi.DDrop

/-! # Constructing the residue tree from the pressure gap -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter
namespace Family
variable (W : Family) {a c η : ℝ}

def Sparse (η : ℝ) := ∀ᶠ n : ℕ in atTop, W.total n ≤ exp ((log 2-2*η)*n)

lemma avg (hs : W.Sparse η) (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n r, (2/2^m)*∑ s ∈ bits m, W.mass (n+m) (join n r s) ≤
      exp (-η*m) * W.mass n r := by
  filter_upwards [hs,eventually_slope he (log 2 + log W.D)] with m hm hm'
  intro n r
  have ht := W.mass_nn n r
  have hd := W.D_pos
  refine (mul_le_mul_of_nonneg_left (W.avg_raw n m r) (by positivity : (0:ℝ) ≤ 2/2^m)).trans ?_
  rw [show 2/(2:ℝ)^m * (W.D*W.mass n r*W.total m) =
    (2/2^m*W.D * W.total m)*W.mass n r by ring]
  apply mul_le_mul_of_nonneg_right _ ht
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2/2^m*W.D)).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) hd.ne',log_div (by norm_num) (by positivity),log_pow,log_exp,log_exp]
  linarith

lemma make (hs : W.Sparse η) (he : 0 < η) (ha : Rate W.top a) (hc : 0 < c) :
    ∃ C : ℝ, ∃ L : ℕ, 0 < C ∧ 0 < L ∧ Tree W.mass (a+c) η C L := by
  have hp (n : ℕ) := zero_lt_one.trans_le (W.top_ge n)
  have hd := W.D_pos
  obtain ⟨B,hB⟩ := finite_overhead (fun n => log (W.top n)) (a+c)
    (by filter_upwards [ha.upper hc] with n hn using hn.le)
  have ht (n : ℕ) : W.D * W.top n ≤ W.D * exp B * exp ((a+c)*n) := by
    rw [mul_assoc,← exp_add,add_comm B]
    exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (hp n)).mp (hB n)) hd.le
  have hc' : 0 < c/2 := by positivity
  obtain ⟨L,hL,hL1,hL2,hL3⟩ := ((W.avg hs he).and ((eventually_gt_atTop 0).and
    ((ha.upper hc').and (eventually_slope hc' (log W.D))))).exists
  refine ⟨W.D * exp B,L,by positivity,hL1,W.mass_nn,W.period,?_,?_,?_,hL⟩
  · intro n z
    exact (W.le_top n z).trans ((le_mul_of_one_le_left (hp n).le W.one).trans (ht n))
  · intro j k z
    exact (W.descend j k z).trans (mul_le_mul_of_nonneg_right (ht k) (W.mass_nn j z))
  intro j z
  refine (W.descend j L z).trans (mul_le_mul_of_nonneg_right ?_ (W.mass_nn ..))
  rw [← log_le_log_iff (mul_pos hd (hp L)) (exp_pos _),log_mul hd.ne' (hp L).ne',log_exp]
  linarith

lemma energy_lower {q v : ℝ} (hq : 1 < q) (ha : Rate W.top a) (hv : v < a) :
    ∀ᶠ n : ℕ in atTop, exp (v*q*n) ≤ powerSum W.mass q n := by
  filter_upwards [ha.lower (sub_pos.mpr hv)] with n hn
  refine le_trans ?_ (W.energy_top hq n)
  rw [rpow_def_of_pos (zero_lt_one.trans_le (W.top_ge n)),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hn.le (by linarith : 0 ≤ q)]

end Family

end
end Astra.Dyad
