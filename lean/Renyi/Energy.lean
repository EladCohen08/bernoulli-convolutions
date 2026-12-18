import Renyi.Density
import Renyi.Rate

/-! # Comparing the branch energy with the energy of the law -/

open MeasureTheory Real Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

lemma energy_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 < q) (hf : HasDensityIn μ q) :
    0 < ∫ x, density μ x ^ q := by
  have hn : 0 ≤ fun x => density μ x ^ q := fun x => rpow_nonneg (density_nn μ x) _
  refine (integral_nonneg hn).lt_of_ne fun he => ?_
  have hh := (integral_eq_zero_iff_of_nonneg hn (density_power hq hf)).mp he.symm
  have hz : density μ =ᵐ[volume] 0 := by
    filter_upwards [hh] with x hx
    exact (rpow_eq_zero (density_nn _ _) hq.ne').mp hx
  have hd := integral_congr_ae hz
  change (∫ x, density μ x) = ∫ _x : ℝ, (0:ℝ) at hd
  rw [show (∫ x, density μ x) = 1 from density_one hf.1,integral_zero] at hd
  exact one_ne_zero hd

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

/-- Normalized mass moment. The normalization is chosen so that the
total integral of the q-th powers of the branches is R times the energy. -/
def R (q : ℝ) (n : ℕ) := Z A l q n * (l^n) ^ (1-q)

variable {l} {q : ℝ}

lemma R_pos (hl : 0 < l) (q : ℝ) (n : ℕ) : 0 < R A l q n :=
  mul_pos (z_pos ..) (Real.rpow_pos_of_pos (pow_pos hl _) _)

lemma log_R (hl : 0 < l) (hq : 1 < q) (n : ℕ) :
    log (R A l q n) = (q-1) * (n * log l⁻¹ - H A l q n) := by
  have hz := z_pos A l q n
  have hp := pow_pos hl n
  rw [R,log_mul hz.ne' (by positivity),log_rpow hp,log_pow,log_inv,H,mul_sub,
    mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  ring

lemma R_le_one_iff (hl : 0 < l) (hq : 1 < q) (n : ℕ) :
    R A l q n ≤ 1 ↔ n * log l⁻¹ ≤ H A l q n := by
  rw [← log_le_log_iff (R_pos A hl q n) zero_lt_one,log_one,log_R A hl hq,
    ← le_div_iff₀' (sub_pos.mpr hq),zero_div,sub_nonpos]

lemma R_bound (hl : 0 < l) (hq : 1 < q) (n : ℕ) :
    R A l q n ≤ exp (-((q-1) * (h A l q - log l⁻¹)) * n) := by
  rw [← Real.log_le_iff_le_exp (R_pos A hl q n),log_R A hl hq]
  linarith only [mul_le_mul_of_nonneg_left (rate_le_block A l hq n) (sub_pos.mpr hq).le]

variable [MeasurableSpace α]

def branchEnergy (l q : ℝ) (n : ℕ) (x : ℝ) := ∑ a ∈ atoms A l n, G A l n a x ^ q

lemma power_G (hl : 0 < l) (q : ℝ) {n : ℕ} {a : ℝ} (ha : a ∈ atoms A l n) (x : ℝ) :
    G A l n a x ^ q = (weight A l n a / l^n)^q *
      (density (law A l) ((x-a)/l^n))^q :=
  Real.mul_rpow (div_pos (weight_pos A l ha) (pow_pos hl _)).le (density_nn _ _)

lemma G_power_int (hl : 0 < l) (hi : Integrable (fun x => density (law A l) x ^ q))
    {n : ℕ} {a : ℝ} (ha : a ∈ atoms A l n) :
    Integrable (fun x => G A l n a x ^ q) := by
  simp_rw [power_G A hl q ha]
  exact ((hi.comp_div (pow_pos hl n).ne').comp_sub_right a).const_mul _

lemma branchEnergy_int (hl : 0 < l) (hi : Integrable (fun x => density (law A l) x ^ q))
    (n : ℕ) : Integrable (branchEnergy A l q n) :=
  integrable_finsetSum _ (fun _ ha => G_power_int A hl hi ha)

theorem energy_identity (hl : 0 < l) (hi : Integrable (fun x => density (law A l) x ^ q))
    (n : ℕ) :
    (∫ x, branchEnergy A l q n x) = R A l q n * ∫ x, density (law A l) x ^ q := by
  unfold branchEnergy R Z
  rw [integral_finsetSum _ (fun _ ha => G_power_int A hl hi ha),sum_mul,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [power_G A hl q ha]
  rw [integral_const_mul,transform (fun y => density (law A l) y ^ q) a (pow_pos hl _),
    Real.div_rpow (weight_pos A l ha).le (pow_pos hl n).le,
    Real.rpow_sub (pow_pos hl n),Real.rpow_one]
  ring

variable [MeasurableSingletonClass α]

theorem finite_obstruction (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hf : HasDensityIn (law A l) q) (n : ℕ) : R A l q n ≤ 1 := by
  have hq' : 0 < q := by linarith
  have hi := density_power hq' hf
  apply le_of_mul_le_mul_right _ (energy_pos hq' hf)
  rw [one_mul,← energy_identity A hl hi n]
  apply integral_mono_ae (branchEnergy_int A hl hi n) hi
  filter_upwards [sum_G A hl hu hf.1 n] with x he
  change _ ≤ density (law A l) x ^ q
  rw [← he]
  exact sum_pow_le (fun a ha => G_nn A hl ha x) hq

theorem necessary (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hf : HasDensityIn (law A l) q) : log l⁻¹ ≤ h A l q := by
  apply ge_of_tendsto (h_limit A l hq)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (R_le_one_iff A hl hq n).mp (finite_obstruction A hl hu hq hf n)

end
end Astra.Renyi
#print axioms Astra.Renyi.necessary
