import Renyi.OLocal

/-! # The pressure of the coarse observation -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {q β a : ℝ}

lemma en_lower {I Ω : Type} [Fintype Ω] (P : Law Ω) (c : Ω → I) (hq : 1 < q) {R : ℝ}
    (hr : ((univ.image c).card : ℝ) ≤ R) :
    1 ≤ R^(q-1) * en P c q := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ.image c) hq.le
    (fun i _ => hist_nn P c i)
  rw [hist_one,one_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hr
    (sub_nonneg.mpr hq.le)) (en_pos P c q).le)

lemma coarse_log_lb (hb : 1 < β) (hq : 1 < q) (n : ℕ) :
    -(q-1)*log 3 - (q-1)*log β*n ≤ log (coarse A β q n) := by
  have hp : 0 < β := by linarith
  have hr : ((univ.image (bin A β n)).card : ℝ) ≤ 3*β^n := by
    apply le_trans (neighbors (z := 0) (R := β^n) (by positivity) ?_)
    · linarith [one_le_pow₀ hb.le (n := n)]
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    have he := abs_le.mp (block_bound A hb n x)
    have ht := Int.floor_le (tip A β n x)
    have hl : 0 ≤ block A β n x :=
      mul_nonneg (amp_pos hb).le (sum_nonneg fun i _ =>
        mul_nonneg (pow_nonneg (by positivity) _) (A.lo _))
    have h0 : 0 ≤ bin A β n x := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hl)
    rw [sub_zero,abs_of_nonneg (by exact_mod_cast h0 : (0:ℝ) ≤ bin A β n x)]
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h := log_le_log zero_lt_one (en_lower (wordLaw A n) (bin A β n) hq (R := 3*β^n)
    (by convert hr using 1; congr 3; exact Subsingleton.elim ..))
  change log 1 ≤ log ((3*β^n)^(q-1) * coarse A β q n) at h
  rw [log_one,log_mul (by positivity) (coarse_pos A β q n).ne',log_rpow (by positivity),
    log_mul (by norm_num) (by positivity),log_pow] at h
  linarith

def Slope (β q a : ℝ) :=
  Tendsto (fun n : ℕ => -log (coarse A β q n) / n) atTop (𝓝 a)

theorem has_slope (hb : 1 < β) (hq : 1 < q) :
    ∃ a : ℝ, Slope A β q a := by
  let C := (13:ℝ)^(q-1)*13^q
  have hC : 0 < C := by unfold C; positivity
  let f := fun n => log (coarse A β q n) + log C
  have hs : Subadditive f := by
    intro m n
    have hh := log_le_log (coarse_pos A β q (m+n)) (coarse_submult A hb hq m n)
    change _ ≤ log (C * _) at hh
    rw [log_mul hC.ne' (mul_pos (coarse_pos A β q m) (coarse_pos A β q n)).ne',
      log_mul (coarse_pos A β q m).ne' (coarse_pos A β q n).ne'] at hh
    unfold f
    linarith
  have hd : BddBelow (Set.range fun n : ℕ => f n / n) := by
    let d := -(q-1)*log 3 + log C
    refine ⟨-|d| - (q-1)*log β,?_⟩
    rintro _ ⟨n,rfl⟩
    have h1 := mul_nonneg (sub_nonneg.mpr hq.le) (log_nonneg hb.le)
    cases n with
    | zero => simp only [Nat.cast_zero,div_zero]; linarith [abs_nonneg d]
    | succ n =>
      apply (le_div_iff₀ (show (0:ℝ) < (n+1:ℕ) by positivity)).mpr
      have ht : 1 ≤ (↑(n+1:ℕ):ℝ) := by norm_cast; omega
      have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg d)
      have h2 := neg_le_abs d
      unfold f
      have hed : d = -(q-1)*log 3 + log C := rfl
      linarith only [coarse_log_lb A hb hq (n+1),hh,h2,hed]
  refine ⟨-hs.lim,?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log C)).sub
    (hs.tendsto_lim hd)
  rw [zero_sub] at ht
  apply ht.congr
  intro n
  unfold f
  ring

namespace Slope
variable {A}

lemma upper (h : Slope A β q a) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, log (coarse A β q n) ≤ (ε-a)*n + C := by
  obtain ⟨C,hC⟩ := finite_overhead (fun n => log (coarse A β q n)) (ε-a) (by
    filter_upwards [h.eventually (eventually_gt_nhds (show a-ε < a by linarith)),
      eventually_gt_atTop 0] with n hn hn'
    linarith [(lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp hn])
  exact ⟨|C|,abs_nonneg _,fun n => (hC n).trans (by linarith [le_abs_self C])⟩

lemma lower (h : Slope A β q a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -(a+ε)*n ≤ log (coarse A β q n) := by
  filter_upwards [h.eventually (eventually_lt_nhds (show a < a+ε by linarith)),
    eventually_gt_atTop 0] with n hn hn'
  linarith [(div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp hn]

lemma ceiling (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q) :
    a ≤ (q-1)*log β ∧ a ≤ (q-1)*Renyi.h A β⁻¹ q := by
  constructor
  · by_contra! hf
    obtain ⟨b,hb',ha⟩ := exists_between hf
    obtain ⟨n,hn,ht,h0⟩ := ((h.eventually (eventually_gt_nhds ha)).and
      ((eventually_slope (sub_pos.mpr hb') ((q-1)*log 3)).and (eventually_gt_atTop 0))).exists
    have hh := (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp hn
    linarith only [coarse_log_lb A hb hq n,ht,hh]
  have hh := (Renyi.h_limit A β⁻¹ hq).const_mul (q-1)
  refine le_of_tendsto_of_tendsto' h hh fun n => ?_
  rw [← mul_div_assoc,Renyi.H,mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  exact div_le_div_of_nonneg_right
    (neg_le_neg (log_le_log (Renyi.z_pos ..) (coarse_exact A β hq n))) (by positivity)

end Slope
end
end Astra.Orders
