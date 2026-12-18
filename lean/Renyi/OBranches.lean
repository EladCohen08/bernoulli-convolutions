import Renyi.OFlow

/-! # The two types of children in the affinity estimate -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β q r B : ℝ}
    {m n j : ℕ} {u : ℤ} {s : Finset ℤ} {W : ℕ → ℤ → ℝ}

def fee := 10*latticeC + 164480*9
lemma fee_pos : 0 < fee := by unfold fee; linarith [latticeC_one]

def cut (B r : ℝ) := exp (5*r) / B
lemma cut_pos (hb : 0 < B) (r : ℝ) : 0 < cut B r := div_pos (exp_pos _) hb

lemma Flow.all (h : Flow B r W) (hb : 1 ≤ B) (hr : 0 ≤ r)
    (hs : ∀ v ∈ s, |(u:ℝ) - v/B| ≤ 2) (j : ℕ) :
    ∑ v ∈ s, W (j+1) v ≤ fee * exp (5*r) * W j u := by
  have hp : 0 < B := by linarith
  have ht : (s.card:ℝ) ≤ 5*B := by
    refine (neighbors (z := B*u) (by positivity : 0 ≤ 2*B) (fun v hv => ?_)).trans (by linarith)
    rw [abs_sub_comm,← mul_div_cancel₀ (v:ℝ) hp.ne',← mul_sub,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (hs _ hv) hp.le
  refine (h.step j u s hs).trans (mul_le_mul_of_nonneg_right ?_ (h.nn j u))
  have hh : exp (5*r)/B * s.card ≤ 5*exp (5*r) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos (5*r)).le]
  unfold fare fee
  have hg := one_le_exp (by positivity : 0 ≤ 5*r)
  nlinarith only [hh, hg, mul_le_mul_of_nonneg_left hg (zero_le_one.trans latticeC_one)]

lemma Flow.heavy (h : Flow (β^n) r W) (hb : 1 < β) (hn : 4 ≤ β^n)
    (hs : ∀ v ∈ s, child β n u v)
    (hh : ∀ v ∈ s, cut (β^n) r * near A β m u < near A β (m+n) v) (j : ℕ) :
    ∑ v ∈ s, W (j+1) v ≤ fee * W j u := by
  refine (h.step j u s hs).trans (mul_le_mul_of_nonneg_right ?_ (h.nn j u))
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp [fee,fare]
  have hg := (sum_lt_sum_of_nonempty hne hh).trans_le (child_sum A hb hn hs)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hg
  have he := lt_of_mul_lt_mul_right hg (near_nn A β m u)
  unfold fare fee
  unfold cut at he
  linarith

lemma light_en (hb : 1 < β) (hn : 4 ≤ β^n) (hq : 1 < q)
    (hs : ∀ v ∈ s, child β n u v)
    (hh : ∀ v ∈ s, near A β (m+n) v ≤ cut (β^n) r * near A β m u) :
    ∑ v ∈ s, (near A β (m+n) v)^q ≤
      (near A β m u)^q * (9 * cut (β^n) r ^ (q-1)) := by
  have ht := cut_pos (show 0 < β^n by linarith) r
  have hp := near_nn A β m u
  calc
    _ ≤ ∑ v ∈ s, near A β (m+n) v * (cut (β^n) r * near A β m u)^(q-1) := by
      refine sum_le_sum fun v hv => ?_
      rw [power_step (near_nn ..) hq]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (near_nn ..) (hh v hv)
        (sub_nonneg.mpr hq.le)) (near_nn ..)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (child_sum A hb hn hs)
        (rpow_nonneg (mul_nonneg ht.le hp) _)).trans_eq ?_
      rw [mul_rpow ht.le hp,power_step hp hq]
      ring

end
end Astra.Orders
