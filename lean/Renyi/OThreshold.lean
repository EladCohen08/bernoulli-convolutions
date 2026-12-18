import Renyi.OSigned
import Renyi.Witness

/-! # Full dimension at the boundary of density integrability -/
open Real MeasureTheory
open scoped ENNReal
namespace Astra.Orders
open Density Renyi
noncomputable section
variable {p l q : ℝ}

theorem binary_dimension (hl : 0 < l) (hu : l < 1)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (hq : 1 < q) :
    HasLqDimension (bernoulliConv l p) q
      (min 1 ((-log (p^q+(1-p)^q)/(q-1))/log l⁻¹)) := by
  have he := positive_dimension (binary hp hp') ((one_lt_inv₀ hl).mpr hu) hq
  rw [inv_inv,Renyi.binary_law,binary_h hd] at he
  exact he

lemma strict_bin_entropy (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1/2)
    (hq : 1 < q) :
    -log (p^q+(1-p)^q)/(q-1) < binEntropy p := by
  have ht := sub_pos.mpr hp'
  have he := sub_pos.mpr hq
  have hn : p^(q-1) ≠ (1-p)^(q-1) := by
    intro h
    have hh := congrArg log h
    rw [log_rpow hp,log_rpow ht,mul_right_inj' he.ne'] at hh
    have hh' : p = 1-p := log_injOn_pos hp ht hh
    exact hne (by linarith only [hh'])
  have hj := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr (rpow_pos_of_pos hp _))
    (Set.mem_Ioi.mpr (rpow_pos_of_pos ht _)) hn hp ht (by ring)
  simp only [smul_eq_mul,log_rpow hp,log_rpow ht,← power_step hp.le hq,
    ← power_step ht.le hq] at hj
  rw [div_lt_iff₀ he,binEntropy,log_inv,log_inv]
  linarith only [hj]

/-- At every prescribed order, the critical curve gives full dimension
and a density which fails to belong to the corresponding L^q space. -/
theorem binary_boundary (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1/2)
    (hq : 1 < q) (he : p^q+(1-p)^q = l^(q-1)) :
    HasLqDimension (bernoulliConv l p) q 1 ∧ Rough (bernoulliConv l p) q := by
  have hl0 : 0 < l := by linarith
  have hb := (one_lt_inv₀ hl0).mpr hu
  have hc : l⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith
  have hd' : NoOverlap (l⁻¹)⁻¹ := by rwa [inv_inv]
  have ht := sub_pos.mpr hq
  have hval : -log (p^q+(1-p)^q)/(q-1) = log l⁻¹ := by
    rw [he,log_rpow hl0,log_inv,neg_div,mul_div_cancel_left₀ _ ht.ne']
  have hi := strict_bin_entropy hp hp' hne hq
  rw [hval] at hi
  have hac := (no_overlap_density_iff hb hc ha.inv hd' hp hp').mpr hi
  rw [inv_inv] at hac
  refine ⟨?_,hac,fun hf => ?_⟩
  · simpa only [hval,div_self (log_pos hb).ne',min_self] using
      binary_dimension hl0 hu hd hp hp' hq
  obtain ⟨hp0,hs⟩ := nonexceptional hl hu hd
  have hr := strict_real_digits (binary hp hp') hb hc ha.inv hp0 hs hq
  rw [inv_inv,Renyi.binary_law,binary_h hd,hval] at hr
  exact (lt_irrefl _) (hr ⟨hac,hf⟩)

end
end Astra.Orders
#print axioms Astra.Orders.binary_boundary
