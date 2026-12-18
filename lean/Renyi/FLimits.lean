import Renyi.FCombine
import Renyi.OQualify

/-! # No uniform gain is compatible with the limiting slope -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ q a g γ D κ : ℝ}

lemma forbidden (h : Slope A β q a) (hq : 1 < q) (hg : 0 < γ) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 0 < N → ¬Saves A β q γ M N := by
  have hq0 : 0 < q := by linarith
  let u := γ*q/4
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.lower hu)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0,
    h.eventually (eventually_gt_nhds (show a-u < a by linarith)),
    eventually_slope (by positivity : 0 < 2*u) (q*log 2+log (stepFactor q))]
    with M hM hM' hs ht N hN he
  have hw := (lt_div_iff₀ (show (0:ℝ) < M by positivity)).mp hs
  have h1 := hk (M*N) (hM.trans (Nat.le_mul_of_pos_right _ hN))
  have hp := coarse_pos A β q M
  have hu' := stepFactor_pos q
  have hh := log_le_log (coarse_pos A β q (M*N)) he
  rw [log_mul (by positivity) (by positivity),log_rpow (by norm_num),
    log_mul (by positivity) (by positivity),log_rpow (exp_pos _),log_exp,
    log_pow,log_mul hu'.ne' hp.ne'] at hh
  push_cast at h1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm := le_mul_of_one_le_left (mul_nonneg hq0.le
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))) hn
  have hN' : 0 < (N:ℝ) := by positivity
  have h2 := mul_lt_mul_of_pos_right hw hN'
  have h3 := mul_lt_mul_of_pos_right ht hN'
  unfold u at h1 h2 h3
  linarith only [h1,h2,h3,hh,hm]

lemma log_afford {R : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (b : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ r : ℕ, r ≤ M → b+R*log (r+1:ℝ) ≤ D*M := by
  filter_upwards [(Renyi.cost_small (b+R*log 2) R).eventually (gt_mem_nhds hD),
    eventually_gt_atTop (0:ℕ)] with M he hm r hr
  have hh : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  have ht : (r:ℝ) ≤ M := by exact_mod_cast hr
  have hl := log_le_log (by positivity : (0:ℝ) < r+1) (show (r:ℝ)+1 ≤ 2*M by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hl
  have hv := (div_lt_iff₀ (by positivity : (0:ℝ) < M)).mp he
  linarith only [hv,mul_le_mul_of_nonneg_left hl hR]

lemma low_afford (h : Slope A β q a) (hq : 1 < q) (hD : 0 < D)
    (hd : 3*δ*(q-1) ≤ D) (hg : g*q ≤ D)
    (hκ : κ*((q-1)*Renyi.h A β⁻¹ q) ≤ D)
    (hgap : 5*D ≤ (q-1)*Renyi.h A β⁻¹ q-a) :
    ∀ᶠ M : ℕ in atTop, ∀ n r : ℕ, n+r = M → (r:ℝ) ≤ κ*M →
      lowCost A β q δ n r ≤ coarse A β q M * exp (-(g*M*q)) := by
  have hq0 : 0 < q := by linarith
  filter_upwards [h.lower hD,log_afford hq0.le hD ((q-1)*log 5)]
    with M h1 h2 n r he hr
  have hl := h2 r (by omega)
  have hm : 0 ≤ (M:ℝ) := by positivity
  have hn : (n:ℝ) ≤ M := by exact_mod_cast (show n ≤ M by omega)
  have ht := Renyi.z_pos A β⁻¹ q n
  have hp := coarse_pos A β q M
  have he' : (n:ℝ)+r=M := by exact_mod_cast he
  have hi : 0 ≤ (q-1)*Renyi.h A β⁻¹ q :=
    mul_nonneg (sub_nonneg.mpr hq.le) (ge_of_tendsto' (Renyi.h_limit A β⁻¹ hq)
      (fun n => div_nonneg (Renyi.H_nonneg A β⁻¹ hq n) (by positivity)))
  have h3 := (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)).trans
    (mul_le_mul_of_nonneg_left hn hD.le)
  unfold lowCost smallCost
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_mul (by positivity) (by positivity),log_rpow (by norm_num),
    log_mul (by positivity) ht.ne',log_rpow (exp_pos _),log_exp,log_mul hp.ne' (exp_pos _).ne',log_exp]
  linarith only [h1,hl,h3,exact_upper A β hq n,
    mul_le_mul_of_nonneg_right hg hm,mul_le_mul_of_nonneg_right hgap hm,
    mul_le_mul_of_nonneg_right hr hi,mul_le_mul_of_nonneg_right hκ hm,
    congrArg (fun x => x*((q-1)*Renyi.h A β⁻¹ q)) he']

end
end Astra.Free
