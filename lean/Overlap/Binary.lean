import Overlap.Disk
import Overlap.Endpoint

/-! # The binary classification, including Pisot reciprocals
Equal weights minimize the modulus of each Fourier factor. The
obstruction for fair signs therefore also rules out biased densities. -/
open Real MeasureTheory Filter Topology Finset
namespace Astra.Overlap
open Density
noncomputable section

theorem amplitude_le {a p : ℝ} (ha : 1 < a) (hp : 0 < p) (hq : p < 1) (t : ℝ) :
    amplitude a t ≤ ‖charFun (bernoulliConv a⁻¹ p) (2*(t*π))‖ := by
  have ha0 : 0 < a := by linarith
  refine le_of_tendsto_of_tendsto (amplitude_product ha t).tendsto_prod_nat
    (tendsto_prod_charFun (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha)
      hp.le hq.le (2*(t*π))).norm ?_
  filter_upwards with n
  simp only [norm_prod]
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  have eq : 2 * (t * π) * a⁻¹ ^ i = 2 * (t / a ^ i * π) := by rw [inv_pow]; ring
  rw [eq]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,sq_norm_fac]
  have h := mul_nonneg (sq_nonneg (p-1/2)) (sub_nonneg.mpr (cos_le_one (2*(t/a^i*π))))
  rw [cos_two_mul] at h ⊢
  nlinarith

theorem no_density_pisot {a : ℝ} (ha' : a < 2) (hi : IsPisot a)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) : ¬ bernoulliConv a⁻¹ p ≪ volume := by
  intro hac
  obtain ⟨ha,P,_,hz,hP⟩ := hi
  obtain ⟨L,hL,hlim⟩ := pisot_nondecay ha hz hP ha'.ne
  let μ := bernoulliConv a⁻¹ p
  let f := fun x => ((μ.rnDeriv volume x).toReal : ℂ)
  have ht : Tendsto (fun n : ℕ => -(a^n)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop_atTop_of_one_lt ha)).mono_right
      atBot_le_cocompact
  have hzero : Tendsto (fun n : ℕ => charFun μ (2*(a^n * π))) atTop (𝓝 0) := by
    refine ((Real.zero_at_infty_fourier f).comp ht).congr fun n => ?_
    rw [Function.comp_apply,Real.fourier_real_eq_integral_exp_smul,charFun_apply_real,
      ← integral_rnDeriv_smul hac]
    apply integral_congr_ae
    filter_upwards with x
    rw [show -2 * π * x * -(a ^ n) = 2*(a^n * π)*x by ring]
    simp [f,μ,Complex.real_smul,mul_comm]
  apply hL.not_ge
  refine le_of_tendsto_of_tendsto hlim (by simpa using hzero.norm :
    Tendsto (fun n : ℕ => ‖charFun μ (2*(a^n * π))‖) atTop (𝓝 0)) ?_
  filter_upwards with n
  exact amplitude_le ha hp hq _

theorem rate_le_pisot {a : ℝ} (hi : IsPisot a) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    rate hp hq a⁻¹ ≤ log a := by
  obtain ⟨ha,P,_,hz,hm,hc⟩ := hi
  exact Disk.rate_le_disk ha hz hm (fun z he hn => (hc z he hn).le) hp hq

theorem rate_le_salem {a : ℝ} (hs : IsSalem a) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    rate hp hq a⁻¹ ≤ log a := by
  obtain ⟨ha,P,_,hz,hm,hc,_⟩ := hs
  exact Disk.rate_le_disk ha hz hm hc hp hq

/-- The non-Salem binary criterion. There is no injectivity assumption. -/
theorem non_salem_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hs : ¬ IsSalem a) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    bernoulliConv a⁻¹ p ≪ volume ↔ log a < rate hp hq a⁻¹ := by
  by_cases hi : IsPisot a
  · exact iff_of_false (no_density_pisot ha' hi hp hq) (rate_le_pisot hi hp hq).not_gt
  exact binary_iff hp hq ha ha' halg hi hs

end
end Astra.Overlap
#print axioms Astra.Overlap.non_salem_iff
#print axioms Astra.Overlap.rate_le_salem
