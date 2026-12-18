import Renyi.SqGeometric

/-! # Passing from discrete scales to a full local scaling law -/
open Real Filter Topology
open scoped Classical
namespace Astra.Square
noncomputable section

variable {r c : ℕ → ℝ} {x y : ℝ}

lemma zoom_succ (h : Tendsto (fun n : ℕ => c n / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => c (n+1) / n) atTop (𝓝 x) := by
  have ha := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hb := (h.comp (tendsto_add_atTop_nat 1)).mul (ha.const_add 1)
  rw [add_zero,mul_one] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  field_simp

lemma radii_cover (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ n : ℕ, N ≤ n ∧ r (n+1) < t ∧ t ≤ r n := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (hr N)).filter_mono
    nhdsWithin_le_nhds] with t ht' hN
  have he : ∃ m, r (m+N) < t :=
    ((ht.comp (tendsto_add_atTop_nat N)).eventually (eventually_lt_nhds ht')).exists
  have hm := Nat.find_spec he
  generalize h : Nat.find he = m at hm
  cases m with
  | zero => simp at hm; linarith
  | succ m =>
    refine ⟨m+N,by omega,?_,le_of_not_gt (Nat.find_min he (show m < Nat.find he by omega))⟩
    rwa [show m+N+1 = m.succ+N by omega]

lemma zoom_limit (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Monotone f) (hp : ∀ n, 0 < f (r n)) (hu : ∀ n, f (r n) ≤ 1)
    (hx : Tendsto (fun n : ℕ => -log (f (r n)) / n) atTop (𝓝 x))
    (hy : Tendsto (fun n : ℕ => -log (r n) / n) atTop (𝓝 y)) (hy' : 0 < y) :
    Tendsto (fun t => log (f t) / log t) (𝓝[>] 0) (𝓝 (x/y)) := by
  have h1 := hx.div (zoom_succ hy) hy'.ne'
  have h2 := (zoom_succ hx).div hy hy'.ne'
  have hh : ∀ᶠ n in atTop, ∀ t, r (n+1) < t → t ≤ r n →
      (-log (f (r n)) / n) / (-log (r (n+1)) / n) ≤ log (f t) / log t ∧
      log (f t) / log t ≤ (-log (f (r (n+1))) / n) / (-log (r n) / n) := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_lt_nhds zero_lt_one)]
      with n hn hu' t ht1 ht2
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [div_div_div_cancel_right₀ hn',div_div_div_cancel_right₀ hn',
      ← neg_div_neg_eq (log (f t)) (log t)]
    have ht0 := (hr _).trans ht1
    have hft := (hp _).trans_le (hf ht1.le)
    have hh := neg_pos.mpr (Real.log_neg (hr _) hu')
    have hh' := neg_pos.mpr (Real.log_neg ht0 (ht2.trans_lt hu'))
    constructor
    · exact div_le_div₀ (neg_nonneg.mpr (log_nonpos hft.le ((hf ht2).trans (hu _))))
        (neg_le_neg (log_le_log hft (hf ht2))) hh' (neg_le_neg (log_le_log (hr _) ht1.le))
    exact div_le_div₀ (neg_nonneg.mpr (log_nonpos (hp _).le (hu _)))
      (neg_le_neg (log_le_log (hp _) (hf ht1.le))) hh (neg_le_neg (log_le_log ht0 ht2))
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and (h1.eventually (eventually_gt_nhds hb)))
    filter_upwards [radii_cover hr ht N] with t ht
    obtain ⟨n,hn,ht1,ht2⟩ := ht
    exact (hN n hn).2.trans_le ((hN n hn).1 t ht1 ht2).1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and (h2.eventually (eventually_lt_nhds hb)))
  filter_upwards [radii_cover hr ht N] with t ht
  obtain ⟨n,hn,ht1,ht2⟩ := ht
  exact ((hN n hn).1 t ht1 ht2).2.trans_lt (hN n hn).2

end
end Astra.Square
