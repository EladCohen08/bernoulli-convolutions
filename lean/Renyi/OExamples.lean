import Renyi.OThreshold

/-! # Explicit tests of the entropy and dimension criteria -/
open Real MeasureTheory
open scoped ENNReal
namespace Astra.Orders
open Density Renyi
noncomputable section

theorem critical_bias {l q : ℝ} (hl : 1/2 < l) (hu : l < 1) (hq : 1 < q) :
    ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ p^q + (1-p)^q = l^(q-1) := by
  have hl0 : 0 < l := by linarith
  have he := sub_pos.mpr hq
  let f := fun p : ℝ => p^q + (1-p)^q
  have h0 : l^(q-1) < f 0 := by
    simp only [f,zero_rpow (by linarith : q ≠ 0),sub_zero,one_rpow,zero_add]
    exact rpow_lt_one hl0.le hu he
  have hh : f (1/2) < l^(q-1) := by
    rw [show f (1/2) = (1/2:ℝ)^(q-1) by
      unfold f
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num,power_step (by norm_num : (0:ℝ) ≤ 1/2) hq]
      ring]
    exact rpow_lt_rpow (by norm_num) hl he
  have hc : Continuous f := by
    unfold f
    exact (continuous_id.rpow_const (fun _ => .inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const (fun _ => .inr (by linarith)))
  obtain ⟨p,hp,h⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
    hc.continuousOn (show l^(q-1) ∈ Set.Icc _ _ from ⟨hh.le,h0.le⟩)
  exact ⟨p,hp.1.lt_of_ne (by rintro rfl; exact h0.ne h.symm),
    hp.2.lt_of_ne (by intro e; rw [e] at h; exact hh.ne h),h⟩

theorem every_order {l q : ℝ} (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hq : 1 < q) :
    ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ HasLqDimension (bernoulliConv l p) q 1 ∧
      Rough (bernoulliConv l p) q := by
  obtain ⟨p,hp,hp',he⟩ := critical_bias hl hu hq
  exact ⟨p,hp,hp',binary_boundary hl hu ha hd hp (by linarith) hp'.ne hq he⟩

lemma alg23 : IsAlgebraic ℚ (2/3:ℝ) := by
  simpa using isAlgebraic_algebraMap (A := ℝ) (2/3:ℚ)

lemma free23 : NoOverlap (2/3) := by
  apply noOverlap_of_not_integral
  intro hi
  have ht : IsIntegral ℤ (((2/3:ℚ)):ℝ) := by norm_num; exact hi
  rw [isIntegral_ratCast_iff] at ht
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change (z:ℚ) = 2/3 at hz
  have he : 3*z = 2 := by exact_mod_cast (show 3*(z:ℚ) = 2 by rw [hz]; norm_num)
  omega

theorem full_dimension_rough {q : ℝ} (hq : 1 < q) :
    ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ HasLqDimension (bernoulliConv (2/3) p) q 1 ∧
      Rough (bernoulliConv (2/3) p) q :=
  every_order (by norm_num) (by norm_num) alg23 free23 hq

theorem square_boundary :
    HasLqDimension (bernoulliConv (2/3) (1/2-√3/6)) 2 1 ∧
    Rough (bernoulliConv (2/3) (1/2-√3/6)) 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ht := Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)
  refine binary_boundary (by norm_num) (by norm_num) alg23 free23
    (by nlinarith) (by linarith) (by linarith) (by norm_num) ?_
  norm_num
  nlinarith

theorem fair_square : HasDensityIn (bernoulliConv (2/3) (1/2)) 2 :=
  (square_two_thirds (by norm_num) (by norm_num)).mpr (by rw [sub_self,abs_zero]; positivity)

theorem fifth_rough : Rough (bernoulliConv (2/3) (1/5)) 2 := by
  have hac : bernoulliConv (2/3) (1/5) ≪ volume := by
    apply (rational_power_density_iff (by norm_num) (by norm_num) (n := 1) Nat.one_pos
      (q := 2/3) (by norm_num) (by norm_num) (by norm_num)).mpr
    have h := log_lt_log (by positivity : (0:ℝ) < (3/2)^5)
      (by norm_num : (3/2:ℝ)^5 < ((1/5)⁻¹) * ((4/5)⁻¹)^4)
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at h
    rw [show (1:ℝ)/(2/3) = 3/2 by norm_num,binEntropy,show (1:ℝ)-1/5=4/5 by norm_num]
    push_cast at h
    linarith only [h]
  refine ⟨hac,fun hf => ?_⟩
  have he := (binary_square_iff (by norm_num) (by norm_num) alg23 free23
    (by norm_num : (0:ℝ)<1/5) (by norm_num)).mp ⟨hac,hf⟩
  norm_num at he

end
end Astra.Orders
#print axioms Astra.Orders.every_order
#print axioms Astra.Orders.square_boundary
#print axioms Astra.Orders.fair_square
#print axioms Astra.Orders.fifth_rough
