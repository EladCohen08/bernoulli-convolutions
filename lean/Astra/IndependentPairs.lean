import Astra.ManyBits

/-! # Independent pairs at a prescribed scale

Lemma 2 of real-windows.tex for exponentially separated binary sums.
Equality of the laws means equality on *all* real test functions.
No moment, continuity or measurability restrictions are needed on
a test since these distributions are finite.
-/
namespace Astra.Information
noncomputable section
open Real Filter

theorem Mixture.positive {I : Set ℝ} {k : ℕ} {F : TestLaw} (h : Mixture I k F)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) : 0 ≤ F f := by
  induction h generalizing f with
  | zero => exact le_rfl
  | point x => exact hf x
  | add _ _ ih ih' => exact add_nonneg (ih f hf) (ih' f hf)
  | scale ha _ ih => exact mul_nonneg ha (ih f hf)
  | shift x _ ih => exact ih _ (fun t => hf (t+x))
  | @step _ _ x y _ _ ih =>
    exact div_nonneg (add_nonneg (ih _ (fun t => hf (t+x))) (ih _ (fun t => hf (t+y))))
      (by norm_num)

theorem prefix_mass (lam : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    prefixLaw hp hp' lam n 1 = 1 := by
  simp [prefixLaw, Tensor.Law.mean, Tensor.Law.mass_one]

/-- The exceptional submeasure has mass at most n^(-R).
    Each step in every good component is between a*s and b*s. -/
theorem independent_pairs (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / lam) < binEntropy p) :
    ∃ c > (0:ℝ), ∀ b > (0:ℝ), ∀ R > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) b,
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ G H : TestLaw, prefixLaw hp hp' lam n = G + H ∧
          Mixture (Set.Icc (a*s) (b*s)) ⌊c * log n⌋₊ G ∧
          Mixture (Set.Icc (a*s) (b*s)) 0 H ∧ H 1 ≤ (n:ℝ)^(-R) := by
  obtain ⟨c,hc,h⟩ := entropy_packing lam h0 h1 hdist hp hp' hsur
  refine ⟨c/4,by positivity,fun b hb R hR => ?_⟩
  obtain ⟨z,hz,hm⟩ := moment_choice hc hR
  obtain ⟨a,ha,hpack⟩ := h (min b 1) ⟨lt_min hb zero_lt_one,min_le_right _ _⟩ z hz.1
  refine ⟨a,⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩,?_⟩
  filter_upwards [hm,hpack] with n hn he
  intro s hs
  have hl : (0 : ℝ) < lam := h0
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hP : Packed lam p hp hp' n ⌊c * log n⌋₊ a b s z := by
    obtain ⟨j,l,hjl,ho,hg⟩ := he s hs
    refine ⟨j,l,hjl,ho,fun i => ?_⟩
    obtain ⟨w,hw,hpair,hw'⟩ := hg i
    exact ⟨w,hw,hpair.mono (fun _ _ hxy => ⟨hxy.1, hxy.2.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hs'.le)⟩),hw'⟩
  obtain ⟨_,hC,hF⟩ := hP.weighted hl hz.1.le hz.1.le
  obtain ⟨G,H,hid,hG,hH,herr⟩ := hF.extract hz.1.le hz.2.le ⌊c/4 * log n⌋₊
  exact ⟨G,H,hid,hG,hH, le_of_mul_le_mul_right (herr.trans (hC.trans hn))
    (pow_pos hz.1 _)⟩

end
end Astra.Information
#print axioms Astra.Information.independent_pairs
