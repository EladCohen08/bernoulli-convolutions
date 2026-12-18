import Overlap.Analytic
import Distinct

/-! # The density implication for algebraic contractions with collisions
The height argument from Further/Distinct is applied to nonzero differences
only. Equal values are already merged in the entropy. -/
open NumberField Height Real IntermediateField Finset Polynomial MeasureTheory
namespace Astra.Overlap
open Information Density
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private def difference (x : K) (n : ℕ) (a b : ℕ → Bool) :=
  ∑ i ∈ range n, x^i * (dif a b i : K)

omit [NumberField K] in
private lemma horner (x : K) (n : ℕ) (a b : ℕ → Bool) :
    difference x (n+1) a b =
      x * difference x n (a ·.succ) (b ·.succ) + (dif a b 0 : K) := by
  unfold difference
  rw [sum_range_succ', mul_sum,pow_zero,one_mul]
  simp only [dif,pow_succ',mul_assoc,Nat.succ_eq_add_one]

private lemma linear_height (x : K) (n : ℕ) (a b : ℕ → Bool) :
    logHeight₁ (difference x n a b) ≤
      (totalWeight K * log 2 + logHeight₁ x) * n := by
  induction n generalizing a b with
  | zero => simp [difference]
  | succ n ih =>
    rw [horner,Nat.cast_succ]
    have hd : logHeight₁ (dif a b 0 : K) = 0 := by
      unfold dif
      cases a 0 <;> cases b 0 <;> simp
    refine (logHeight₁_add_le _ _).trans ?_
    linarith only [hd,logHeight₁_mul_le x (difference x n (a ·.succ) (b ·.succ)),
      ih (a ·.succ) (b ·.succ)]

private lemma value_le_exp (x : K) (w : InfinitePlace K) : w x ≤ exp (logHeight₁ x) := by
  refine (Fourier.le_exp_posLog (apply_nonneg w x)).trans (exp_le_exp.mpr ?_)
  rw [Fourier.logHeight₁_eq_psum, Fourier.psum]
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  exact (le_mul_of_one_le_left posLog_nonneg hw).trans
    ((single_le_sum (f := fun v : InfinitePlace K => (v.mult:ℝ) * log⁺ (v x))
      (fun _ _ => mul_nonneg (by positivity) posLog_nonneg) (mem_univ w)).trans
      (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)))


private def pad {n : ℕ} (u : Fin n → Bool) (i : ℕ) := if h : i < n then u ⟨i,h⟩ else false

private lemma pad_sum {n : ℕ} (x : ℝ) (u : Fin n → Bool) :
    ∑ i ∈ range n, x^i * dig (pad u i) = value n x u := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [value, Information.digits, pad]

theorem separated {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F) :
    Separated a⁻¹ := by
  let := h.nf
  let z := AdjoinSimple.gen ℚ a
  refine ⟨totalWeight ℚ⟮a⟯ * log 2 + logHeight₁ z⁻¹,fun n x v he => ?_⟩
  let u := pad x
  let b := pad v
  let y := difference z⁻¹ n u b
  let f := algebraMap ℚ⟮a⟯ ℝ
  have heq : f y = ∑ i ∈ range n, a⁻¹ ^ i * dig (u i) - ∑ i ∈ range n, a⁻¹ ^ i * dig (b i) := by
    simp only [f,y,difference,z,map_sum,map_mul,map_pow,map_inv₀,AdjoinSimple.algebraMap_gen,
      map_intCast,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [dif,dig,mul_sub]
  rw [show u = pad x from rfl, show b = pad v from rfl, pad_sum, pad_sum] at heq
  have hf : f y ≠ 0 := by rw [heq]; exact sub_ne_zero.mpr he
  rw [← heq,neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) (abs_pos.mpr hf)]
  have hu := value_le_exp y⁻¹ (InfinitePlace.mk (Fourier.AlgBase.φ0 a))
  rw [logHeight₁_inv,InfinitePlace.apply] at hu
  have hw : ‖Fourier.AlgBase.φ0 a y⁻¹‖ = |f y|⁻¹ := by
    simp [Fourier.AlgBase.φ0,f]
  rw [hw] at hu
  exact hu.trans (exp_le_exp.mpr (linear_height z⁻¹ n u b))

/-- Supercritical entropy rate implies absolute continuity. In particular,
the statement does not assume distinct words give distinct sums. -/
theorem algebraic_ac {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hsur : log a < rate hp hp' a⁻¹) :
    bernoulliConv a⁻¹ p ≪ volume := by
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
  exact density_of_fine hl hu hp hp' (fine_of_separated hp hp' (separated h))
    (by simpa using hsur) (biased_decay h hp hp')

lemma value_injective {lam : ℝ} (hd : NoOverlap lam) (n : ℕ) :
    Function.Injective (value n lam) := by
    intro x y he
    ext i
    by_contra hne
    apply hd n (pad x) (pad y) ⟨i,i.isLt,by simpa [pad] using hne⟩
    rw [pad_sum,pad_sum,he]

theorem entropy_distinct {lam : ℝ} (hd : NoOverlap lam) {p : ℝ}
    (hp : 0 < p) (hu : p < 1) (n : ℕ) :
    entropy hp hu lam n = n * binEntropy p := by
  have hi := value_injective hd n
  rw [← coin_entropy hp hu n]
  exact terminal_entropy _ (by intro i b; simp only [coin]; split <;> linarith) _ hi

theorem rate_distinct {lam : ℝ} (hd : NoOverlap lam) {p : ℝ}
    (hp : 0 < p) (hu : p < 1) : rate hp hu lam = binEntropy p := by
  have he (n : ℕ) : entropy hp hu lam (n+1) / ((n:ℝ)+1) = binEntropy p := by
    rw [entropy_distinct hd, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)]
  simp only [rate,he,ciInf_const]

theorem distinct_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a)
    (hd : NoOverlap a⁻¹) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    bernoulliConv a⁻¹ p ≪ volume ↔ log a < rate hp hu a⁻¹ := by
  rw [rate_distinct hd]
  exact distinct_density_iff ha ha' halg hi hs hd hp hu

end
end Astra.Overlap
#print axioms Astra.Overlap.algebraic_ac
#print axioms Astra.Overlap.distinct_iff
