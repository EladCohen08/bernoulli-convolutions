import Astra.RealWindows
import Astra.PairMass

/-! # Choosing a window for a fair pair

An aggregate entropy surplus suffices. Weight each candidate window by
its mean information minus the threshold. This removes the need for a
separate upper bound on the entropy of an individual window.
-/
open Finset Real
namespace Astra.Information
noncomputable section
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (L : Tensor.Law ι α)

private lemma lower_tail (g : (ι → α) → ℝ) (u : ℝ) (h : u ≤ L.mean g) :
    (∑ x, if g x < u then L.wt x else 0) * (L.mean g - u)^2 ≤ variance L g := by
  have he := centered L g (L.mean g)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  rw [← he, sum_mul]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    apply mul_le_mul_of_nonneg_left _ (L.wt_nonneg x)
    nlinarith
  rw [zero_mul]
  exact mul_nonneg (L.wt_nonneg _) (sq_nonneg _)

theorem choose_window (g : ℕ → (ι → α) → ℝ) (s : Finset ℕ) (hs : s.Nonempty)
    (u V : ℝ) (hu : 0 < u)
    (hE : 3 * u * s.card ≤ ∑ i ∈ s, L.mean (g i))
    (hV : ∑ i ∈ s, variance L (g i) ≤ V) :
    ∃ i ∈ s, (∑ x, if g i x < u then L.wt x else 0) ≤ V / (u^2 * s.card) := by
  let p := fun i => ∑ x, if g i x < u then L.wt x else 0
  have hn : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hV0 := le_trans (sum_nonneg fun i _ => variance_nonneg L (g i)) hV
  by_contra! h
  have hv : 0 < V := by
    by_contra! he
    have hz : ∀ i ∈ s, L.mean (g i) ≤ u := by
      intro i hi
      by_contra! hm
      have ht : 0 < p i := lt_of_le_of_lt (by positivity) (h i hi)
      have hp := mul_pos ht (sq_pos_of_pos (sub_pos.mpr hm))
      exact hp.not_ge (((lower_tail L (g i) u hm.le).trans
        (single_le_sum (f := fun j => variance L (g j))
          (fun j _ => variance_nonneg L (g j)) hi)).trans (hV.trans he))
    have hh := hE.trans (sum_le_sum hz)
    rw [sum_const, nsmul_eq_mul] at hh
    nlinarith
  have hi (i) (hi : i ∈ s) :
      V * (L.mean (g i) - 2 * u) < variance L (g i) * (u * s.card) := by
    have hvar := variance_nonneg L (g i)
    rcases lt_or_ge (L.mean (g i)) (2 * u) with hm | hm
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hv (sub_neg.mpr hm))
        (mul_nonneg hvar (by positivity))
    have ht : V < p i * (u ^ 2 * s.card) := (div_lt_iff₀ (by positivity)).mp (h i hi)
    have hp : 0 ≤ p i := le_trans (by positivity) (h i hi).le
    have he := mul_lt_mul_of_pos_right ht (show 0 < L.mean (g i) - u by linarith)
    have hq := mul_le_mul_of_nonneg_left
      (show u * (L.mean (g i) - u) ≤ (L.mean (g i) - u)^2 by nlinarith) hp
    have hq' := mul_le_mul_of_nonneg_right (hq.trans (lower_tail L _ u (by linarith)))
      (show (0 : ℝ) ≤ u * s.card by positivity)
    linarith only [he, hq', mul_pos hv hu]
  have hc := sum_lt_sum_of_nonempty hs hi
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hE hv.le,
    mul_le_mul_of_nonneg_right hV (show (0 : ℝ) ≤ u * s.card by positivity)]

def realCell (f : ι → α → ℝ) (t : ℕ) (x : ι → α) :=
  ⌊(2 : ℝ)^t * ∑ i, f i (x i)⌋

theorem window_pair [Nonempty α] (hp : ∀ i a, 0 < L.p i a)
    (f : ι → α → ℝ) (t : ℕ → ℕ) (ht : Monotone t) (s : Finset ℕ) (hs : s.Nonempty)
    (u : ℝ) (hu : 0 < u)
    (hE : 3 * u * s.card ≤ ∑ i ∈ s, L.mean
      (informationAt f L (t (i+1)) - informationAt f L (t i))) :
    ∃ i ∈ s, ∃ r : (ι → α) → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ L.wt x) ∧
      Paired (allowed (realCell f (t i)) (realCell f (t (i+1)))) (L.wt - r) ∧
      ∑ x, r x ≤ 3 * exp (-u) +
        (2 * (Fintype.card ι : ℝ) * (2 + log (Fintype.card α)) ^ 2 + 64 * (s.card : ℝ)) /
          (u ^ 2 * s.card) := by
  obtain ⟨i,hi,h⟩ := choose_window L _ _ hs u _ hu hE (real_windows f L hp t ht s)
  have hw (x : ι → α) : 0 < L.wt x := prod_pos fun _ _ => hp _ _
  obtain ⟨r,hr,hm,he⟩ := residual_bound hw L.mass_one (realCell f (t i))
    (realCell f (t (i+1))) u
  refine ⟨i,hi,r,hr,hm,he.trans (add_le_add le_rfl ?_)⟩
  simp only [Pi.sub_apply, informationAt, neg_sub_neg] at h
  unfold realCell
  exact h

end
end Astra.Information
#print axioms Astra.Information.window_pair
