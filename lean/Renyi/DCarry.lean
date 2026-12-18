import Renyi.DWeights
import Renyi.DFold

/-! # The carry law on a fibre has no large atoms -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Family
variable (W : Family) {n m : ℕ} {r : ℤ} {δ : ℝ}

def onFibre (h : 0 < W.mass n r) : Law (W.fibre n r) where
  w i := W.w n i.val / W.mass n r
  pos i := div_nonneg (W.pos _ _ (mem_filter.mp i.property).1).le h.le
  total := by
    rw [← sum_div,sum_coe_sort _ (W.w n)]
    exact div_self h.ne'

lemma onFibre_full (h : 0 < W.mass n r) : (W.onFibre h).Full :=
  fun i => div_pos (W.pos _ _ (mem_filter.mp i.property).1) h

def shift (n : ℕ) (r : ℤ) (i : W.fibre n r) := carry n r i.val

lemma shift_inj (n : ℕ) (r : ℤ) : Function.Injective (W.shift n r) := by
  intro i j he
  apply Subtype.ext
  have hi := carry_eq (mem_filter.mp i.property).2
  have hj := carry_eq (mem_filter.mp j.property).2
  unfold shift at he
  rw [he] at hi
  exact hi.trans hj.symm

lemma shift_atom (h : exp (δ*m) ≤ W.mass n r) (v : ℤ) :
    hist (W.onFibre ((exp_pos _).trans_le h)) (W.shift n r) v ≤ exp (-δ*m) := by
  have hh (i : W.fibre n r) : W.w n i.val / W.mass n r ≤ exp (-δ*m) := by
    rw [neg_mul,exp_neg,← one_div]
    exact div_le_div₀ zero_le_one (W.unit _ _ (mem_filter.mp i.property).1) (exp_pos _) h
  by_cases e : ∃ i, W.shift n r i = v
  · obtain ⟨i,rfl⟩ := e
    rw [hist,Law.pr,Law.E,sum_eq_single_of_mem i (mem_univ i),flag_true rfl,mul_one]
    · exact hh i
    exact fun j _ hj => by rw [flag_false fun h => hj (W.shift_inj n r h),mul_zero]
  rw [hist_zero _ (h := fun he => e (by simpa only [mem_image,mem_univ,true_and] using he))]
  exact (exp_pos _).le

lemma shift_width (hr : r ∈ bits n) (i : W.fibre n r) :
    |(W.shift n r i:ℝ)| ≤ 3*3^n := by
  suffices h : |W.shift n r i| ≤ 3*3^n by exact_mod_cast h
  have hv := abs_le.mp (W.size n _ (mem_filter.mp i.property).1)
  have he : i.val = 3^n*r + 2^n*W.shift n r i := carry_eq (mem_filter.mp i.property).2
  obtain ⟨hr0,hr1⟩ := mem_Ico.mp hr
  have h0 : (0:ℤ) < 2^n := by positivity
  have h1 : (0:ℤ) < 3^n := by positivity
  have hb := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ 2^n by omega) h1.le
  have hl := mul_le_mul_of_nonneg_left hr1.le h1.le
  have hu := mul_nonneg h1.le hr0
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ h0).mp <;> linarith

lemma conditional (h : 0 < W.mass n r) (m : ℕ) (s : ℤ) :
    W.mass (n+m) (join n r s) ≤ W.D * W.mass n r *
      blur (W.onFibre h) (W.shift n r) (W.mass m) (3^n*s) := by
  refine (W.children n m r s).trans_eq ?_
  rw [mul_assoc,blur,Law.E]
  apply congrArg (W.D*·)
  rw [mul_sum]
  simp only [onFibre,shift]
  rw [sum_coe_sort _ (fun v =>
    W.mass n r * (W.w n v / W.mass n r * W.mass m (3^n*s-carry n r v)))]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

end Family

end
end Astra.Dyad
