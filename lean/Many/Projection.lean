import Overlap.Conjugate

/-! # Extending an expanding place to arbitrary real digits
Only additivity, scaling by the base, and the value at 1 are used.
Choose a linear functional on the reals over the base field. It need
not be measurable. It is applied only to finite expressions. -/
open NumberField Polynomial IntermediateField Filter
namespace Astra.Many
open Overlap
noncomputable section

structure Detector (a : ℝ) where
  f : ℝ → ℝ
  r : ℝ
  gt : 1 < r
  zero : f 0 = 0
  nn : ∀ x, 0 ≤ f x
  add : ∀ x y, f (x+y) ≤ f x + f y
  scale : ∀ x, f (a*x) = r * f x
  large : ∀ C : ℝ, ∃ (t : ℝ) (z w : ℂ), Offset a z t w ∧ |t| < 1/(1-a⁻¹) ∧ C < f t

variable {a : ℝ}

private lemma linear_scale (L : ℝ →ₗ[ℚ⟮a⟯] ℚ⟮a⟯) (x : ℝ) :
    L (a*x) = AdjoinSimple.gen ℚ a * L x :=
  L.map_smul (AdjoinSimple.gen ℚ a) x

private lemma lift_conjugate (hint : IsIntegral ℤ a) {z : ℂ}
    (hz : aeval z (minpoly ℤ a) = 0) :
    ∃ σ : ℚ⟮a⟯ →ₐ[ℚ] ℂ, σ (AdjoinSimple.gen ℚ a) = z := by
  have hq : IsIntegral ℚ a := hint.tower_top
  let b := adjoin.powerBasis hq
  have hm : minpoly ℚ b.gen = minpoly ℚ a := by
    rw [← minpoly.algHom_eq (ℚ⟮a⟯).val (ℚ⟮a⟯).val.injective b.gen]
    unfold b
    rw [adjoin.powerBasis_gen]
    rfl
  have h0 : aeval z (minpoly ℚ b.gen) = 0 := by
    rw [hm]
    have e := minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ hint
    change minpoly ℚ a = _ at e
    rw [e,aeval_map_algebraMap,hz]
  exact ⟨b.lift z h0,by rw [← adjoin.powerBasis_gen hq]; exact b.lift_gen z h0⟩

theorem integral_detector (ha : 1 < a) (ha' : a < 2) (hint : IsIntegral ℤ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) : Nonempty (Detector a) := by
  obtain ⟨z,hz,hz',hne⟩ := expanding ha hint hi hs
  obtain ⟨σ,hσ⟩ := lift_conjugate hint hz
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ⟮a⟯ (one_ne_zero : (1:ℝ) ≠ 0)
  have eval (t : ℝ) (w : ℂ) (h : Offset a z t w) : σ (L t) = w := by
    induction h with
    | zero => simp
    | @step t w h i j hi hj ih =>
      rw [linear_scale L,map_mul,hσ,map_sub,map_sub,map_add,map_add,ih]
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [hL]
  refine ⟨⟨fun x => ‖σ (L x)‖,‖z‖,hz',by simp,fun _ => norm_nonneg _,?_,?_,?_⟩⟩
  · intro x y
    rw [map_add,map_add]
    exact norm_add_le ..
  · intro x
    rw [linear_scale L,map_mul,hσ,norm_mul]
  · intro C
    obtain ⟨t,w,ho,ht,hw⟩ := conjugate_offsets ha ha' hint hz hz' hne C
    exact ⟨t,z,w,ho,ht,by rw [eval _ _ ho]; exact hw⟩

private lemma finite_detector (ha : 1 < a) (ha' : a < 2) [NumberField ℚ⟮a⟯]
    (v : FinitePlace ℚ⟮a⟯) (hv : 1 < v (AdjoinSimple.gen ℚ a)) :
    Nonempty (Detector a) := by
  have ha0 : 0 < a := by linarith
  let B := 1/(1-a⁻¹)
  have hd : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hb : a < B := by
    unfold B
    rw [lt_div_iff₀ hd,mul_sub,mul_one,mul_inv_cancel₀ ha0.ne']
    linarith
  have he : a*(B-1) = B := by unfold B; field_simp; ring
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ⟮a⟯ (one_ne_zero : (1:ℝ) ≠ 0)
  let r := v (AdjoinSimple.gen ℚ a)
  have hr : 1 < r := hv
  have hv' (x : ℝ) : v (L (a*x)) = r * v (L x) := by
    rw [linear_scale L,map_mul]
  refine ⟨⟨fun x => v (L x),r,hr,by simp,fun _ => apply_nonneg _ _,?_,hv',?_⟩⟩
  · intro x y
    rw [map_add]
    exact map_add_le_add ..
  intro C
  have aux (n : ℕ) : ∃ t : ℝ, Offset a 0 t 0 ∧ 0 ≤ t ∧ t < B ∧ r^(n+1) ≤ v (L t) := by
    induction n with
    | zero =>
      have ho := (Offset.zero (a := a) (z := 0)).step 1 0 (.inr rfl) (.inl rfl)
      refine ⟨a,by simpa using ho,ha0.le,hb,?_⟩
      have h := hv' 1
      rw [mul_one,hL,map_one,mul_one] at h
      simp [h]
    | succ n ih =>
      obtain ⟨t,ho,hlo,hhi,ht⟩ := ih
      have hr0 : 0 < r := by linarith
      rw [pow_succ' r (n+1)]
      by_cases h : t < 1
      · exact ⟨a*t,by simpa using ho.scale,by positivity,by nlinarith,
          by rw [hv']; exact mul_le_mul_of_nonneg_left ht hr0.le⟩
      have hlarge : 1 < v (L t) := (one_lt_pow₀ hr (by omega : n+1 ≠ 0)).trans_le ht
      have hl := FinitePlace.add_le v (L t - 1) 1
      rw [sub_add_cancel,map_one] at hl
      have hsub : v (L t) ≤ v (L (t-1)) := by
        rw [map_sub,hL]
        exact (le_max_iff.mp hl).resolve_right hlarge.not_ge
      refine ⟨a*(t-1),by simpa using ho.step 0 1 (.inl rfl) (.inr rfl),
        by nlinarith,by nlinarith,?_⟩
      rw [hv']
      exact mul_le_mul_of_nonneg_left (ht.trans hsub) hr0.le
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop C)).exists
  obtain ⟨t,ho,hl,ht,hv''⟩ := aux n
  exact ⟨t,0,0,ho,by rwa [abs_of_nonneg hl],
    (hn.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ n))).trans_le hv''⟩

theorem detector (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) : Nonempty (Detector a) := by
  by_cases hint : IsIntegral ℤ a
  · exact integral_detector ha ha' hint hi hs
  obtain ⟨P,hir,hpP,hz⟩ := integer_polynomial halg
  have he : aeval a P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  have h : Fourier.AlgBase a P := ⟨ha, hir, hpP, he, mahler_gap ha hpP hz
    (fun h => hi ⟨ha,P,hir,hz,h⟩) (fun h => hs ⟨ha,P,hir,hz,h⟩)⟩
  let _ := h.nf
  by_contra hn
  have hall (v : FinitePlace ℚ⟮a⟯) : max 1 (v (AdjoinSimple.gen ℚ a)) = 1 :=
    max_eq_left (le_of_not_gt fun hv => hn (finite_detector ha ha' v hv))
  have hb := h.lead_le_finprod
  simp only [hall,finprod_one] at hb
  have hle : P.leadingCoeff ≤ 1 := by exact_mod_cast (le_abs_self _).trans hb
  exact hint ⟨P,show P.leadingCoeff = 1 by omega,he⟩

end
end Astra.Many
#print axioms Astra.Many.detector
