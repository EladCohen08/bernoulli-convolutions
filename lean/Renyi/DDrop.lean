import Renyi.DEnergy
import Renyi.DRate

/-! # Splitting the old fibres by weight -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter Topology
namespace Family
variable (W : Family) {q u δ a v : ℝ} {m n : ℕ}

lemma row_combined (hq : 1 < q) (hs : Strong W.mass q δ u m)
    (hw : (3:ℝ)*3^n ≤ 2^m/2) {r : ℤ} (hr : r ∈ bits n) :
    W.row q n m r ≤ W.D^q * (exp (δ*m*q)*powerSum W.mass q m +
      W.mass n r^q * ((3:ℝ)^q * (powerSum W.mass q m * exp (-u*m)))) := by
  have hD := rpow_nonneg W.D_pos.le q
  have hm := powerSum_nn W.mass_nn q m
  rw [mul_add,← mul_assoc,← mul_assoc]
  by_cases hh : exp (δ*m) ≤ W.mass n r
  · exact le_add_of_nonneg_of_le (by positivity) (W.row_strict hq hs hw hr hh)
  apply le_add_of_le_of_nonneg _ (by have := W.mass_nn n r; positivity)
  refine (W.row_crude hq n m r).trans ?_
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ hD
  refine (Real.rpow_le_rpow (W.mass_nn n r) (le_of_not_ge hh) (by linarith : 0 ≤ q)).trans_eq ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp]

lemma step_combined (hq : 1 < q) (hs : Strong W.mass q δ u m)
    (hw : (3:ℝ)*3^n ≤ 2^m/2) :
    powerSum W.mass q (n+m) ≤ W.D^q * (exp (log 2*n+δ*m*q)*powerSum W.mass q m +
      powerSum W.mass q n * ((3:ℝ)^q * (powerSum W.mass q m * exp (-u*m)))) := by
  rw [powerSum,split_sum]
  refine (sum_le_sum fun r hr => W.row_combined hq hs hw hr).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_bits,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← sum_mul,exp_add,exp_bits,mul_assoc (2^n:ℝ)]
  rfl

lemma width_eventual : ∀ᶠ n : ℕ in atTop, (3:ℝ)*3^n ≤ 2^(2*n)/2 := by
  have h : 0 < 2*log 2 - log 3 := by
    have hh := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
    rw [log_pow] at hh
    norm_num at hh
    linarith
  filter_upwards [eventually_slope h (log 3+log 2)] with n hn
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_div (by positivity) (by norm_num),log_pow,log_pow]
  push_cast
  linarith

lemma rate_drop (hq : 1 < q) (hd : 0 < δ) (hl : log 2 ≤ δ*q) (hu : 0 < u)
    (lower : ∀ᶠ n : ℕ in atTop, exp (4*δ*q*n) ≤ powerSum W.mass q n)
    (hs : ∀ᶠ n in atTop, Strong W.mass q δ u n) : False := by
  obtain ⟨a,ha⟩ := rate_exists (W.energy_ge hq) (one_le_rpow W.one (by linarith : 0 ≤ q))
    (W.energy_submul hq)
  let d := min (δ*q) u
  have hd' : 0 < d := lt_min (mul_pos hd (by linarith)) hu
  have hD := W.D_pos
  refine ha.deny (W.energy_ge hq) hd' (by positivity : 0 < W.D^q * (1+(3:ℝ)^q)) ?_
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega)) tendsto_id
  filter_upwards [lower,ht.eventually hs,width_eventual] with n hn hn' hw
  refine (W.step_combined hq hn' hw).trans ?_
  have hsmall : exp (log 2*n+δ*(↑(2*n):ℝ)*q) ≤ exp (-d*n) * powerSum W.mass q n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right (show d ≤ δ*q from min_le_left ..) (Nat.cast_nonneg n)]
  have hbig : exp (-u*(↑(2*n):ℝ)) ≤ exp (-d*n) := by
    rw [exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show d ≤ u from min_le_right ..) (Nat.cast_nonneg n),
      mul_nonneg hu.le (Nat.cast_nonneg n)]
  have he := powerSum_nn W.mass_nn q (2*n)
  have hf := powerSum_nn W.mass_nn q n
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsmall he)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbig he) (by positivity : 0 ≤ (3:ℝ)^q)) hf))
      (rpow_nonneg hD.le q)) ?_
  exact le_of_eq (by ring)
end Family

end
end Astra.Dyad
