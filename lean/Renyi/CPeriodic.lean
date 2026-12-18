import Renyi.CPadded

/-! # A subseries of small relative frequency with spare collision entropy -/
open Real Filter Topology MeasureTheory
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet)
open Orders (Grouping)
open Renyi (h)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem select_subseries (A : Alphabet α) {l s q : ℝ} (hl : 0 < l) (hu : l < 1)
    (he : Escapes l⁻¹) (hq : 1 < q) (hs : 0 < s) (hs' : s ≤ 2)
    (hg : 2 * log l⁻¹ < s * h A l q) :
    ∃ m k : ℕ, 0 < m ∧ m ≤ k ∧ 2*(m:ℝ) ≤ s*k ∧ Escapes (l^k)⁻¹ ∧
      ∀ B : Grouping A l m, log (l^k)⁻¹ < h B.A (l^k) q := by
  have hb := (one_lt_inv₀ hl).mpr hu
  let χ := log l⁻¹
  have hc : 0 < χ := log_pos hb
  have hg' : 0 < h A l q - 2*χ/s := sub_pos.mpr ((div_lt_iff₀' hs).mpr hg)
  obtain ⟨C,d,hC,hL⟩ := Renyi.all_lists A hl hu
  obtain ⟨m,hm,hcost⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Renyi.cost_small (log C + 2*χ) d).eventually (gt_mem_nhds hg'))).exists
  let j := ⌈2*(m:ℝ)/s⌉₊
  have hm0 : 0 < (m:ℝ) := by positivity
  have hjl : 2*(m:ℝ)/s ≤ j := Nat.le_ceil _
  have hju : (j:ℝ) < 2*m/s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmj : m ≤ j := by
    exact_mod_cast (show (m:ℝ) ≤ j from le_trans ((le_div_iff₀ hs).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hs' hm0.le])) hjl)
  obtain ⟨k,hjk,hkj,hk⟩ : ∃ k : ℕ, j ≤ k ∧ k ≤ j+1 ∧ Escapes (l⁻¹^k) := by
    rcases he.consecutive hb (hm.trans_le hmj) with hh|hh
    · exact ⟨j,le_rfl,Nat.le_succ _,hh⟩
    exact ⟨j+1,Nat.le_succ _,le_rfl,hh⟩
  refine ⟨m,k,hm,hmj.trans hjk,(div_le_iff₀' hs).mp
    (hjl.trans (Nat.cast_le.mpr hjk)),by rwa [← inv_pow],fun B => ?_⟩
  refine lt_of_lt_of_le ?_ (padded_rate B (hmj.trans hjk) hl (by positivity) (hL m hm) hq)
  have h1 := (div_lt_iff₀ hm0).mp hcost
  have h2 : (k:ℝ) ≤ 2*m/s+2 := by
    have hh : (k:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hkj
    linarith only [hh,hju]
  rw [← inv_pow,log_pow,log_mul hC.ne' (by positivity),log_rpow (by positivity)]
  change (k:ℝ) * χ < _
  linarith only [mul_le_mul_of_nonneg_right h2 hc.le,h1,
    show 2*(m:ℝ)/s*χ = (2*χ/s)*m by ring]

end
end Astra.Regularity
#print axioms Astra.Regularity.select_subseries
