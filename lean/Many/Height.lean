import Many.Analytic
import Many.Decay

/-! # Unequal algebraic values are exponentially separated -/
open NumberField Height Real IntermediateField Finset Polynomial MeasureTheory
namespace Astra.Many
open Information Density
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private lemma value_le_exp (x : K) (w : InfinitePlace K) : w x ≤ exp (logHeight₁ x) := by
  refine (Fourier.le_exp_posLog (apply_nonneg w x)).trans (exp_le_exp.mpr ?_)
  rw [Fourier.logHeight₁_eq_psum, Fourier.psum]
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  exact (le_mul_of_one_le_left posLog_nonneg hw).trans
    ((single_le_sum (f := fun v : InfinitePlace K => (v.mult:ℝ) * log⁺ (v x))
      (fun _ _ => mul_nonneg (by positivity) posLog_nonneg) (mem_univ w)).trans
      (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)))

variable {α : Type} [Fintype α] (A : Alphabet α)

private def diff (d : α → K) (x : K) (n : ℕ) (u v : Word α n) :=
  ∑ i : Fin n, x^(i:ℕ) * (d (u i) - d (v i))

omit [Fintype α] in
private lemma linear (d : α → K) (x : K) {B : ℝ}
    (hb : ∀ i j, logHeight₁ (d i - d j) ≤ B) (n : ℕ) (u v : Word α n) :
    logHeight₁ (diff d x n u v) ≤ (totalWeight K * log 2 + logHeight₁ x + B) * n := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    let y := diff d x n (fun i => u i.succ) (fun i => v i.succ)
    have he : diff d x (n+1) u v = x*y + (d (u 0) - d (v 0)) := by
      unfold y diff
      rw [Fin.sum_univ_succ,mul_sum,add_comm]
      simp [pow_succ',mul_assoc]
    rw [he,Nat.cast_succ]
    refine (logHeight₁_add_le _ _).trans ?_
    have hy : logHeight₁ y ≤ _ := ih (fun i => u i.succ) (fun i => v i.succ)
    linarith only [hb (u 0) (v 0),logHeight₁_mul_le x y,hy]

private lemma of_field (L : IntermediateField ℚ ℝ) [NumberField L] (x : L) (d : α → L)
    (hd : ∀ i, (d i : ℝ) = A.d i) : Separated A (x:ℝ) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : α × α => logHeight₁ (d ij.1 - d ij.2))).bddAbove
  refine ⟨totalWeight L * log 2 + logHeight₁ x + B,fun n u v he => ?_⟩
  let y := diff d x n u v
  let f := Complex.ofRealHom.comp L.val.toRingHom
  have heq : (y:ℝ) = val A n (x:ℝ) u - val A n (x:ℝ) v := by
    change L.val y = _
    simp only [y,diff,map_sum,map_mul,map_pow,map_sub,val,term,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (x:ℝ)^(i:ℕ) * ((d (u i):ℝ) - (d (v i):ℝ)) = _
    rw [hd,hd,mul_sub]
  have hf : (y:ℝ) ≠ 0 := by rw [heq]; exact sub_ne_zero.mpr he
  rw [← heq,neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) (abs_pos.mpr hf)]
  have hh := value_le_exp y⁻¹ (InfinitePlace.mk f)
  rw [logHeight₁_inv,InfinitePlace.apply,map_inv₀,norm_inv] at hh
  have hnorm : ‖f y‖ = |(y:ℝ)| := by
    change ‖((y:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [hnorm] at hh
  exact hh.trans (exp_le_exp.mpr (linear d x (fun i j => hB ⟨(i,j),rfl⟩) n u v))

theorem separated {lam : ℝ} (hl : IsAlgebraic ℚ lam) (hd : ∀ i, IsAlgebraic ℚ (A.d i)) :
    Separated A lam := by
  let S := insert lam (Set.range A.d)
  let L := IntermediateField.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range A.d).insert lam
  have hfin : Finite S := hS
  have hL : FiniteDimensional ℚ L := finiteDimensional_adjoin (by
    rintro x (rfl|⟨i,rfl⟩)
    · exact hl.isIntegral
    · exact (hd i).isIntegral)
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let x : L := ⟨lam,subset_adjoin ℚ S (Set.mem_insert _ _)⟩
  let d : α → L := fun i => ⟨A.d i,subset_adjoin ℚ S (.inr ⟨i,rfl⟩)⟩
  exact of_field A L x d (fun _ => rfl)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem algebraic_ac {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a)
    (hd : ∀ i, IsAlgebraic ℚ (A.d i)) (hsur : log a < rate A a⁻¹) :
    law A a⁻¹ ≪ volume := by
  obtain ⟨P,hir,hpP,hz⟩ := integer_polynomial halg
  have he : aeval a P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  have h : Fourier.AlgBase a P := ⟨ha, hir, hpP, he, mahler_gap ha hpP hz
    (fun h => hi ⟨ha,P,hir,hz,h⟩) (fun h => hs ⟨ha,P,hir,hz,h⟩)⟩
  have hl : 1/2 < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) h.α_pos]
    exact ha'
  have hu := inv_lt_one_of_one_lt₀ ha
  exact density_of_fine A hl hu (fine_of_separated A (separated A halg.inv hd))
    (by simpa using hsur) (biased_decay A h)

end
end Astra.Many
#print axioms Astra.Many.algebraic_ac
