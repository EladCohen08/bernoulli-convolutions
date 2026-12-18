import Renyi.RVVariational
import Renyi.SqDistinct

/-! # Binary cross entropy and the order selecting a prescribed frequency -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Density RandomSeries
variable {p r q l : ℝ}


/-- Cross entropy of a binary law of bias r against one of bias p. -/
def crossEntropy (r p : ℝ) := r*log p⁻¹ + (1-r)*log (1-p)⁻¹

lemma cross_bound (hp : 0 < p) (hu : p < 1) (hr : 0 < r) (hr' : r < 1) (q : ℝ) :
    binEntropy r ≤ q * crossEntropy r p + log (p^q+(1-p)^q) := by
  have hp' := sub_pos.mpr hu
  have h := sub_pos.mpr hr'
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (div_pos (rpow_pos_of_pos hp q) hr))
    (Set.mem_Ioi.mpr (div_pos (rpow_pos_of_pos hp' q) h))
    hr.le h.le (by ring)
  simp only [smul_eq_mul,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ h.ne',
    log_div (rpow_pos_of_pos hp _).ne' hr.ne',log_div (rpow_pos_of_pos hp' _).ne' h.ne',
    log_rpow hp,log_rpow hp'] at hj
  rw [crossEntropy,binEntropy,log_inv,log_inv,log_inv,log_inv]
  linarith only [hj]

lemma cross_eq (hp : 0 < p) (hu : p < 1) (hr : 0 < r) (hr' : r < 1)
    (h : q*(log p-log (1-p)) = log r - log (1-r)) :
    q * crossEntropy r p + log (p^q+(1-p)^q) = binEntropy r := by
  have hp' := sub_pos.mpr hu
  have h' := sub_pos.mpr hr'
  have he : p^q/r = (1-p)^q/(1-r) := by
    refine log_injOn_pos (div_pos (rpow_pos_of_pos hp q) hr)
      (div_pos (rpow_pos_of_pos hp' q) h') ?_
    change log (p^q/r) = log ((1-p)^q/(1-r))
    rw [log_div (rpow_pos_of_pos hp q).ne' hr.ne',log_div (by positivity) h'.ne',log_rpow hp,log_rpow hp']
    linarith only [h]
  have hg : p^q+(1-p)^q = p^q/r := by
    have he' : (1-p)^q = (p^q/r)*(1-r) := by rw [he,div_mul_cancel₀ _ h'.ne']
    rw [he']
    field_simp
    ring
  rw [hg,log_div (by positivity) hr.ne',log_rpow hp,crossEntropy,binEntropy,
    log_inv,log_inv,log_inv,log_inv]
  linarith only [h,congrArg (fun t => r*t) h]

lemma odds_monotone (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1) :
    log p - log (1-p) ≤ log r - log (1-r) :=
  sub_le_sub (log_le_log hp hpr) (log_le_log (sub_pos.mpr hr) (by linarith))

lemma cross_contact (hp : 0 < p) (hu : p < 1) (hr : 0 < r) (hr' : r < 1)
    (h : (p ≤ r ∧ r < 1/2) ∨ (1/2 < r ∧ r ≤ p)) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q * crossEntropy r p + log (p^q+(1-p)^q) = binEntropy r := by
  let d := fun x => log x - log (1-x)
  have hq : 0 < d r / d p ∧ d r / d p ≤ 1 ∧ d p ≠ 0 := by
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · have hn : d r < 0 := sub_neg.mpr (log_lt_log hr (by linarith))
      have hm := odds_monotone hp h hr'
      have ht : d p < 0 := lt_of_le_of_lt hm hn
      exact ⟨div_pos_of_neg_of_neg hn ht,(div_le_one_of_neg ht).mpr hm,ht.ne⟩
    have hn : 0 < d r := sub_pos.mpr (log_lt_log (by linarith) (by linarith))
    have hm := odds_monotone hr h' hu
    have ht : 0 < d p := hn.trans_le hm
    exact ⟨div_pos hn ht,(div_le_one ht).mpr hm,ht.ne'⟩
  exact ⟨_,hq.1,hq.2.1,cross_eq hp hu hr hr' (div_mul_cancel₀ _ hq.2.2)⟩

end
end Astra.Scenery
