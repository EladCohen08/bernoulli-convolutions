import Renyi.LProjection

/-! # Passing from block entropies to a lower bound at all lengths -/
open Real Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section

lemma all_lengths {m : ℕ} (hm : 0 < m) {f g : ℕ → ℝ} {a b : ℝ}
    (he : ∀ k r : ℕ, g k ≤ f (r+m*k)) (ht : Tendsto (fun k : ℕ => g k/k) atTop (𝓝 a))
    (hb : m*b < a) : ∀ᶠ n : ℕ in atTop, b < f n / n := by
  have h := ht.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (m*|b|))
  rw [sub_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually (eventually_gt_nhds hb)).and
    (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (m*N),eventually_gt_atTop 0] with n hn hn'
  have hk : N ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])
  obtain ⟨h1,h2⟩ := hN _ hk
  rw [← sub_div,lt_div_iff₀ (by positivity : (0:ℝ) < (n/m:ℕ))] at h1
  have h3 := he (n/m) (n%m)
  rw [Nat.mod_add_div] at h3
  have h4 : (n:ℝ) = (n%m:ℕ) + (m:ℝ)*(n/m:ℕ) := by exact_mod_cast (Nat.mod_add_div n m).symm
  have h5 : ((n%m:ℕ):ℝ)*b ≤ (m:ℝ)*|b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity : 0 ≤ ((n%m:ℕ):ℝ))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hm).le) (abs_nonneg b))
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < n),h4]
  linarith only [h1,h3,h5]

lemma limit_payoff {s : ℕ → ℝ} {a : ℝ} (ht : Tendsto (fun k : ℕ => s k / k) atTop (𝓝 a))
    (q C D : ℝ) :
    Tendsto (fun k : ℕ => ((1-q)*(s k-C)-q*(k*D))/k) atTop (𝓝 ((1-q)*a - q*D)) := by
  have h := ((ht.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C)).const_mul
    (1-q)).sub (tendsto_const_nhds (x := q*D))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [sub_div,mul_div_assoc,mul_div_assoc q,mul_div_cancel_left₀ _ (by positivity :
    (k:ℝ) ≠ 0),sub_div]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {m : ℕ} {β q K b : ℝ}

theorem lower_score (hb : 1 < β) (hm : 0 < m) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hK : 1 ≤ K) (hk : Many.ListBound A β⁻¹ (val A m β⁻¹) K)
    {R : Law (Word α m)} (hr : R.Full)
    (hs : m*b < score R (wordLaw A m) (val A m β⁻¹) q (m*log β) - (1-q)*log K) :
    ∀ᶠ n : ℕ in atTop, b < log (coarse A β q n)/n := by
  obtain ⟨C⟩ := grouping A β⁻¹ hm
  have he := rate_block C hr (by positivity) (by linarith) hk
  have hp := one_lt_pow₀ hb hm.ne'
  refine all_lengths hm (block_lower C hr hb hm hq hu)
    (limit_payoff (mesh_limit (reweight C hr) hp) _ _ _) ?_
  have hm' : min (m*log β) (R.H (val A m β⁻¹)) - log K ≤
      min (log (β^m)) (Many.rate (reweight C hr) (β^m)⁻¹) := by
    rw [log_pow,← inv_pow]
    exact le_min ((sub_le_self _ (log_nonneg hK)).trans (min_le_left _ _))
      ((sub_le_sub (min_le_right _ _) le_rfl).trans he)
  unfold score at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hu)]

theorem lower_block (hb : 1 < β) (hm : 0 < m) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hK : 1 ≤ K) (hk : Many.ListBound A β⁻¹ (val A m β⁻¹) K)
    (hs : m*b < blockValue A β q m - (1-q)*log K) :
    ∀ᶠ n : ℕ in atTop, b < log (coarse A β q n)/n := by
  obtain ⟨R,hr,he⟩ := attained (Free.full_word A m) (val A m β⁻¹) (m*log β) hq hu
  apply lower_score hb hm hq hu hK hk hr
  rwa [← he]

end
end Astra.Low
