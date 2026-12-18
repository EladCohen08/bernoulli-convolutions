import Renyi.SqCoarse

/-! # The collision exponent on geometric scales -/
open Real Finset Filter Topology MeasureTheory
open scoped Classical
namespace Astra.Square
open Many (Alphabet law)
open Renyi (radius)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β l ε : ℝ} {Q : ℕ}

lemma long_rad (hq : LongPeriod β Q) (hb : 1 < β) (n : ℕ) :
    5 * radius β⁻¹ n ≤ 1/(β^n * angle Q) := by
  have h0 : 0 < β := by linarith
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have he := angle_pos hq.pos
  unfold radius
  rw [inv_pow]
  have hx := hq.tiny
  field_simp at hx ⊢
  linarith [mul_pos h0 he]

lemma pair_exponent (hb : 1 < β) (hs : BoundedScales β (differences A))
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ collision A β⁻¹ n (5*radius β⁻¹ n) →
      (min (log β) (Renyi.h A β⁻¹ 2)-ε)*n-C ≤ -log t := by
  have h0 : 0 < β := by linarith
  obtain ⟨Q,hq⟩ := long_period hb
  have he : 0 < ε/2 := by positivity
  obtain ⟨u,hu,hu1,ht⟩ := block_input A hb hq hs he
  obtain ⟨C,hC⟩ := pressure_bound (penalty_regular A hb hq.toPeriod hu hu1)
    (penalty_even A Q u) ht _ he
  refine ⟨C+log 2,fun n t ht' hp => ?_⟩
  have hh := true_pairs A hb Q hu hu1 n
  rw [← collision_grid A hq.toPeriod n h0] at hh
  have hm := mass_pos h0 (penalty A Q u) n
  have hb' := log_le_log (mul_pos (pow_pos h0 n) ht')
    ((mul_le_mul_of_nonneg_left (hp.trans (collision_mono A _ n (long_rad hq hb n)))
      (pow_pos h0 n).le).trans hh)
  rw [log_mul (by positivity) ht'.ne',log_pow,log_mul (by norm_num) hm.ne'] at hb'
  have hg : max 0 (log β - (Renyi.h A β⁻¹ 2 - ε/2)) + ε/2 ≤
      log β - (min (log β) (Renyi.h A β⁻¹ 2)-ε) := by
    apply (le_sub_iff_add_le).mp
    rw [max_le_iff]
    constructor
    · linarith [min_le_left (log β) (Renyi.h A β⁻¹ 2)]
    linarith [min_le_right (log β) (Renyi.h A β⁻¹ 2)]
  linarith only [hb',hC n,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) n)]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem sampled_limit (ha : |l| = β⁻¹) (hb : 1 < β)
    (hs : BoundedScales β (differences A)) :
    Tendsto (fun n : ℕ => -log (correlation (law A l) (3*radius β⁻¹ n)) / n)
      atTop (𝓝 (min (log β) (Renyi.h A β⁻¹ 2))) := by
  let c := fun n => correlation (law A l) (3*radius β⁻¹ n)
  have hh := sampled_bounds A ha hb
  have hp (n) : 0 < c n := (Renyi.z_pos A β⁻¹ 2 n).trans_le (hh n).1
  have h0 : 0 < β := by linarith
  refine tendsto_order.mpr ⟨fun b h => ?_,fun b h => ?_⟩
  · obtain ⟨s,hb',hs'⟩ := exists_between h
    obtain ⟨C,hC⟩ := pair_exponent A hb hs (sub_pos.mpr hs')
    filter_upwards [eventually_gt_atTop 0,eventually_slope (sub_pos.mpr hb') C] with n hn ht
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hC n (c n) (hp n) (hh n).2.2,ht]
  rcases min_lt_iff.mp h with h|h
  · filter_upwards [eventually_gt_atTop 0,eventually_slope (sub_pos.mpr h) (log 3)] with n hn ht
    have hu := log_le_log zero_lt_one (hh n).2.1
    change log 1 ≤ log (3*β^n*c n) at hu
    rw [log_one,log_mul (by positivity) (hp n).ne',log_mul (by norm_num) (by positivity),log_pow] at hu
    apply (div_lt_iff₀ (by positivity)).mpr
    change -log (c n) < _
    linarith only [ht,hu]
  filter_upwards [(Renyi.h_limit A β⁻¹ (by norm_num : (1:ℝ)<2)).eventually
    (eventually_lt_nhds h)] with n hn
  apply lt_of_le_of_lt _ hn
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Renyi.H,show (2:ℝ)-1 = 1 by norm_num,div_one]
  exact neg_le_neg (log_le_log (Renyi.z_pos A β⁻¹ 2 n) (hh n).1)

end
end Astra.Square
#print axioms Astra.Square.sampled_limit
