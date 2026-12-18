import Astra.MixtureBand
import Astra.PrefixMeasure

/-! # A uniform power saving on every scale in the prefix

This is the pointwise estimate (4) of real-windows.tex in finite-law
notation. The factors 1/s on both sides have been cancelled.
-/
open Real Filter MeasureTheory
open scoped Topology
namespace Astra.Information
noncomputable section

theorem saving_power {a c M : ℝ} (ha : 0 < a) (ha' : a ≤ 1/64)
    (hc : 0 < c) : ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      M * saving a ⌊c * log n⌋₊ ≤ (n:ℝ)^(-ε) := by
  let q := √(√(contraction a))
  obtain ⟨hθ,hθ'⟩ := contraction_range ha ha'
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by
    unfold q
    rw [sqrt_lt (by positivity) zero_le_one,one_pow,sqrt_lt hθ.le zero_le_one,one_pow]
    exact hθ'
  have ht : Tendsto (fun k : ℕ => M * (2 + 2*(k:ℝ)^2) * q^k) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (M*2)
    have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq.le hq1).const_mul (M*2)
    have h := h1.add h2
    rw [mul_zero,zero_add] at h
    exact h.congr fun k => by ring
  have hnk : Tendsto (fun n : ℕ => ⌊c * log n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have hqlog := log_neg hq hq1
  refine ⟨-(c * log q), neg_pos.mpr (mul_neg_of_pos_of_neg hc hqlog),?_⟩
  filter_upwards [(ht.comp hnk).eventually_le_const hq, eventually_gt_atTop 0] with n he hn
  let k := ⌊c * log n⌋₊
  change M * (2 + 2*(k:ℝ)^2) * q^k ≤ q at he
  calc
    M * saving a k = M * (2 + 2*(k:ℝ)^2) * q^k * q^k := by
      unfold saving
      rw [← mul_assoc,show √(contraction a) = q^2 from (sq_sqrt (sqrt_nonneg _)).symm,
        pow_right_comm]
      ring
    _ ≤ q^(k+1) := by rw [pow_succ' q k]; exact mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [neg_neg,← log_le_log_iff (by positivity) (by positivity), log_pow,
        log_rpow (by positivity), Nat.cast_add,Nat.cast_one]
      have he' : c * log n ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one _).le
      linarith only [mul_le_mul_of_nonpos_right he' hqlog.le]

/-- A submeasure common to all x at a fixed scale, with a power
    saving independent of n and s. -/
theorem prefix_band (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / lam) < binEntropy p) {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu : Annular M u) (ht : ∀ x, |u x| ≤ M * bell x ^ 2)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ H : TestLaw, H 1 ≤ (n:ℝ)^(-R) ∧
          (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ H f ∧ H f ≤ prefixLaw hp hp' lam n f) ∧
          (∀ x, |prefixLaw hp hp' lam n (testAt x s u)| ≤
            (n:ℝ)^(-ε) * prefixLaw hp hp' lam n (testAt x s bell) +
              2 * M * H (testAt x s bell)) ∧
          (∃ I : Set ℝ, Mixture I 0 H) := by
  obtain ⟨c,hc,h⟩ := independent_pairs lam h0 h1 hdist hp hp' hsur
  obtain ⟨a,ha,hpair⟩ := h (1/64) (by norm_num) R hR
  obtain ⟨ε,hε,he⟩ := saving_power (M := M) ha.1 ha.2.le hc
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,hpair] with n he' hn
  intro s hs
  have hl : (0:ℝ) < lam := h0
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  obtain ⟨G,H,hid,hG,hH,herr⟩ := hn s hs
  rw [hid]
  refine ⟨H,herr,fun f hf => ⟨hH.positive _ hf,le_add_of_nonneg_left (hG.positive _ hf)⟩,
    ?_,_,hH⟩
  intro x
  have hb : ∀ y, 0 ≤ testAt x s bell y := fun _ => (bell_pos _).le
  have hv := Averaged.start hu ht a
  have hg := hG.contraction_bound ha.1 ha.2.le hs' hM hv x
  have hh := hH.contraction_bound ha.1 ha.2.le hs' hM hv x
  have hs0 : saving a 0 = 2 := by simp [saving]
  rw [zero_add,hs0] at hh
  rw [Pi.add_apply,Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add (hg.trans ?_) (hh.trans_eq (by ring)))
  exact mul_le_mul he' (le_add_of_nonneg_right (hH.positive _ hb))
    (hG.positive _ hb) (by positivity)

end
end Astra.Information
#print axioms Astra.Information.prefix_band
