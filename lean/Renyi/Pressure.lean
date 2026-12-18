import Renyi.Shannon

/-! # Interpolation in the order of exact Rényi entropy -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

/-- The negative logarithmic moment growth rate. -/
def P (q : ℝ) := (q-1) * h A l q

lemma logZ_concave (n : ℕ) :
    ConcaveOn ℝ (Set.Ici 1) (fun q => -log (Z A l q n)) := by
  refine ⟨convex_Ici _,fun r _ s _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul] at hab ⊢
  have hr := z_pos A l r n
  have hs := z_pos A l s n
  let V := Z A l r n ^ a * Z A l s n ^ b
  have hv : 0 < V := by unfold V; positivity
  have hc : Z A l (a*r+b*s) n / V ≤ 1 := by
    unfold Z
    rw [sum_div]
    calc
      _ ≤ ∑ x ∈ atoms A l n, (a * (weight A l n x ^ r / Z A l r n) +
          b * (weight A l n x ^ s / Z A l s n)) := by
        refine sum_le_sum fun x hx => ?_
        have hw := weight_pos A l hx
        have he := Real.geom_mean_le_arith_mean2_weighted ha hb
          (show 0 ≤ weight A l n x ^ r / Z A l r n by positivity)
          (show 0 ≤ weight A l n x ^ s / Z A l s n by positivity) hab
        rw [Real.div_rpow (by positivity) hr.le,Real.div_rpow (by positivity) hs.le,
          div_mul_div_comm,← Real.rpow_mul hw.le,← Real.rpow_mul hw.le,
          ← Real.rpow_add hw,mul_comm r a,mul_comm s b] at he
        exact he
      _ = 1 := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div]
        change a * (Z A l r n/Z A l r n) + b * (Z A l s n/Z A l s n) = 1
        rw [div_self hr.ne',div_self hs.ne',mul_one,mul_one,hab]
  have hu := log_le_log (z_pos A l _ n) ((div_le_one hv).mp hc)
  unfold V at hu
  rw [log_mul (by positivity) (by positivity),log_rpow hr,log_rpow hs] at hu
  linarith only [hu]

lemma P_limit {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ => -log (Z A l q n) / n) atTop (𝓝 (P A l q)) := by
  rcases hq.eq_or_lt with rfl|hq
  · simp [P]
  have he (n : ℕ) : (q-1)*(H A l q n / n) = -log (Z A l q n)/n := by
    rw [← mul_div_assoc,H,mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  exact ((h_limit A l hq).const_mul _).congr' (Eventually.of_forall he)

theorem concave : ConcaveOn ℝ (Set.Ici 1) (P A l) := by
  refine ⟨convex_Ici _,fun r hr s hs a b ha hb hab => ?_⟩
  have hc := (convex_Ici (1:ℝ)) hr hs ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  refine le_of_tendsto_of_tendsto' (((P_limit A l hr).const_mul a).add
    ((P_limit A l hs).const_mul b)) (P_limit A l hc) (fun n => ?_)
  have hh := (logZ_concave A l n).2 hr hs ha hb hab
  simp only [smul_eq_mul] at hh
  simp only [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

private lemma anti {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 1) f)
    (h1 : f 1 = 0) {r q : ℝ} (hr : 1 < r) (hrq : r ≤ q) :
    f q / (q-1) ≤ f r / (r-1) := by
  have hq := hr.trans_le hrq
  have hh := hf.slope_anti (show (1:ℝ) ∈ Set.Ici 1 from le_refl (1:ℝ)) ⟨hr.le,hr.ne'⟩ ⟨hq.le,hq.ne'⟩ hrq
  simpa only [slope_def_field,h1,sub_zero] using hh

theorem h_anti {r q : ℝ} (hr : 1 < r) (hrq : r ≤ q) : h A l q ≤ h A l r := by
  have ht := anti (concave A l) (by simp [P]) hr hrq
  simpa only [P,mul_div_cancel_left₀ _ (sub_pos.mpr hr).ne',
    mul_div_cancel_left₀ _ (sub_pos.mpr (hr.trans_le hrq)).ne'] using ht

lemma H_anti {r q : ℝ} (hr : 1 < r) (hrq : r ≤ q) (n : ℕ) :
    H A l q n ≤ H A l r n :=
  anti (logZ_concave A l n) (by simp) hr hrq

lemma H_le_Shannon {q : ℝ} (hq : 1 < q) (n : ℕ) : H A l q n ≤ entropy A l n := by
  apply ge_of_tendsto (H_to_Shannon A l n)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,(eventually_lt_nhds (sub_pos.mpr hq)).filter_mono nhdsWithin_le_nhds]
    with t ht' ht''
  exact H_anti A l (by linarith) (by linarith) _

theorem h_le_Shannon {q : ℝ} (hq : 1 < q) : h A l q ≤ rate A l :=
  le_of_tendsto_of_tendsto' (h_limit A l hq) (entropy_limit A l)
    (fun n => div_le_div_of_nonneg_right (H_le_Shannon A l hq n) (by positivity))

theorem h_continuous : ContinuousOn (h A l) (Set.Ioi 1) := by
  have ht := (concave A l).continuousOn_interior
  rw [interior_Ici] at ht
  apply (ht.div (continuousOn_id.sub continuousOn_const)
    (fun x hx => (sub_pos.mpr (show (1:ℝ) < x from hx)).ne')).congr
  intro q hq
  exact (mul_div_cancel_left₀ _ (sub_pos.mpr (show (1:ℝ) < q from hq)).ne').symm

theorem h_to_Shannon (hl : 0 < l) (hk : CheapLists A l) :
    Tendsto (h A l) (𝓝[>] (1:ℝ)) (𝓝 (rate A l)) := by
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨r,hr,_,hr'⟩ := order_from_Shannon A l hl hk (by norm_num : (1:ℝ)<2) hb
    filter_upwards [ht,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with s hs hsr
    exact hr'.trans_le (h_anti A l hs hsr.le)
  · exact ht.mono fun _ hr => (h_le_Shannon A l hr).trans_lt hb

theorem interpolate {r q s b : ℝ} (hr : 1 < r) (hrq : r < q) (hqs : q < s)
    (h1 : b < h A l r) (h2 : b ≤ h A l s) : b < h A l q := by
  have hc := (concave A l).slope_anti_adjacent hr.le ((hr.trans hrq).trans hqs).le hrq hqs
  rw [div_le_div_iff₀ (sub_pos.mpr hqs) (sub_pos.mpr hrq)] at hc
  unfold P at hc
  by_contra! hn
  have h3 := mul_lt_mul_of_pos_left h1 (mul_pos (sub_pos.mpr hqs) (sub_pos.mpr hr))
  have h4 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sub_pos.mpr hrq).le (sub_pos.mpr ((hr.trans hrq).trans hqs)).le)
  have h5 := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (sub_pos.mpr (hrq.trans hqs)).le (sub_pos.mpr (hr.trans hrq)).le)
  linarith only [h3,h4,h5,hc]

end
end Astra.Renyi
#print axioms Astra.Renyi.interpolate
#print axioms Astra.Renyi.h_to_Shannon
