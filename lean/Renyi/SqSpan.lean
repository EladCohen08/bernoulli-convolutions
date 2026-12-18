import Renyi.SqMain

/-! # Separated scales of small algebraic linear forms

A finite-dimensional family of real linear forms with coefficients of
logarithmic height at most Cn cannot have a long chain of values separated
by factors exp(Dn). The real arguments need no arithmetic assumptions.
-/
open NumberField Height Real Finset
open scoped Classical
namespace Astra.Square.Scales
noncomputable section

variable {ι : Type} (L : IntermediateField ℚ ℝ) [NumberField L]

lemma local_size (x : L) : |(x : ℝ)| ≤ exp (logHeight₁ x) := by
  let w := InfinitePlace.mk (Complex.ofRealHom.comp L.val.toRingHom)
  have he : w x = |(x:ℝ)| := by
    change ‖((x:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [← he]
  refine (Fourier.le_exp_posLog (apply_nonneg w x)).trans (exp_le_exp.mpr ?_)
  rw [Fourier.logHeight₁_eq_psum,Fourier.psum]
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
  exact (le_mul_of_one_le_left posLog_nonneg hw).trans
    ((single_le_sum (f := fun v : InfinitePlace L => (v.mult:ℝ) * log⁺ (v x))
      (fun _ _ => mul_nonneg (by positivity) posLog_nonneg) (mem_univ w)).trans
      (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)))

def form (s : Finset ι) (z : ι → ℝ) (v : ι → L) := ∑ a ∈ s, (v a:ℝ) * z a

def reduce (v w : ι → L) (a i : ι) := v i - (v a / w a) * w i

omit [NumberField L] in
lemma reduce_form {a : ι} {s : Finset ι} (ha : a ∈ s) (z : ι → ℝ)
    (v w : ι → L) (hw : w a ≠ 0) :
    form L (s.erase a) z (reduce L v w a) =
    form L s z v - ((v a / w a : L):ℝ) * form L s z w := by
  unfold form
  rw [sum_erase_eq_sub ha,show reduce L v w a a = 0 by
    rw [reduce,div_mul_cancel₀ _ hw,sub_self]]
  simp only [IntermediateField.coe_zero,zero_mul,sub_zero,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change L.val (v i - v a / w a * w i) * z i = _
  rw [map_sub,map_mul,sub_mul,mul_assoc]
  rfl

lemma quotient_height {x y : L} {B : ℝ} (hx : logHeight₁ x ≤ B) (hy : logHeight₁ y ≤ B) :
    logHeight₁ (x/y) ≤ 2*B := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (by rw [logHeight₁_inv]; linarith)

lemma reduce_height {v w : ι → L} {C : ℝ} {n : ℕ}
    (hv : ∀ i, logHeight₁ (v i) ≤ C*n) (hw : ∀ i, logHeight₁ (w i) ≤ C*n)
    (hn : 0 < n) (a i : ι) :
    logHeight₁ (reduce L v w a i) ≤ (totalWeight L * log 2 + 4*C)*n := by
  have h0 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n by exact_mod_cast hn)
    (show 0 ≤ totalWeight L * log 2 by positivity)
  apply (logHeight₁_sub_le _ _).trans
  have hh := (logHeight₁_mul_le (v a/w a) (w i)).trans
    (add_le_add (quotient_height L (hv a) (hw a)) (hw i))
  linarith only [hh,h0,hv i]

lemma perturb {x y : ℝ} (h : 2*|y| ≤ |x|) :
    |x| ≤ 2*|x-y| ∧ |x-y| ≤ 2*|x| := by
  have h1 := abs_add_le (x-y) y
  rw [sub_add_cancel] at h1
  constructor <;> linarith [abs_sub x y,abs_nonneg x]

theorem short_chain (m : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∀ s : Finset ι, s.card ≤ m → ∀ z : ι → ℝ, ∀ I : Finset ℕ, ∀ v : ℕ → ι → L,
      (∀ i ∈ I, ∀ a, logHeight₁ (v i a) ≤ C*n) →
      (∀ i ∈ I, 0 < |form L s z (v i)|) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → exp (D*n) * |form L s z (v j)| ≤ |form L s z (v i)|) →
      I.card ≤ m := by
  induction m generalizing C with
  | zero =>
    refine ⟨1,zero_lt_one,fun n _ s hs z I v _ hp _ => ?_⟩
    have he : s = ∅ := card_eq_zero.mp (by omega)
    have hf : I = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa [he,form] using hp i hi
    simp [hf]
  | succ m ih =>
    obtain ⟨D,hD,h⟩ := ih (show 0 < totalWeight L * log 2 + 4*C by positivity)
    refine ⟨log 4 + 2*C + D,by positivity,?_⟩
    intro n hn s hs z I v hv hp hg
    rcases I.eq_empty_or_nonempty with hI | hI
    · simp [hI]
    let j := I.max' hI
    have hj : j ∈ I := I.max'_mem _
    obtain ⟨a,ha,hw⟩ := exists_ne_zero_of_sum_ne_zero (show form L s z (v j) ≠ 0
      from abs_pos.mp (hp _ hj))
    have hw' : v j a ≠ 0 := fun e => hw (by simp [e])
    have h1 (b : ℝ) (hb : 1 < b) (h4 : b ≤ 4) : b ≤ exp (log 4*n) := by
      rw [← log_le_iff_le_exp (by linarith)]
      exact (log_le_log (by linarith) h4).trans (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast hn))
    have h2 : 4*exp (D*n) ≤ exp ((log 4 + 2*C + D)*n) := by
      rw [add_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((h1 4 (by norm_num) le_rfl).trans
        (exp_le_exp.mpr (by nlinarith))) (exp_pos _).le
    have h3 : 2*exp (2*(C*n)) ≤ exp ((log 4 + 2*C + D)*n) := by
      refine (mul_le_mul_of_nonneg_right (h1 2 (by norm_num) (by norm_num))
        (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      nlinarith
    let u := fun i => reduce L (v i) (v j) a
    have hdist (i : ℕ) (hi : i ∈ I.erase j) :
        |form L s z (v i)| ≤ 2*|form L (s.erase a) z (u i)| ∧
        |form L (s.erase a) z (u i)| ≤ 2*|form L s z (v i)| := by
      have hi' := (mem_erase.mp hi).2
      have h4 := hg i hi' j hj (I.lt_max'_of_mem_erase_max' hI hi)
      unfold u
      rw [reduce_form L ha z _ _ hw']
      apply perturb
      rw [abs_mul,← mul_assoc]
      have hh := (local_size L _).trans (exp_le_exp.mpr (quotient_height L (hv i hi' a) (hv j hj a)))
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans h3)
        (abs_nonneg _)).trans h4
    have herase := card_erase_add_one hj
    have hcard : (s.erase a).card ≤ m := by have := card_erase_add_one ha; omega
    suffices (I.erase j).card ≤ m by omega
    apply h n hn _ hcard z _ u
    · exact fun i hi => reduce_height L (hv i (mem_erase.mp hi).2) (hv j hj) hn a
    · intro i hi
      linarith only [hp i (mem_erase.mp hi).2,(hdist i hi).1]
    · intro i hi r hr hir
      have hh := hg i (mem_erase.mp hi).2 r (mem_erase.mp hr).2 hir
      have he := (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans hh
      linarith only [he,(hdist i hi).1,
        mul_le_mul_of_nonneg_left (hdist r hr).2 (exp_pos (D*n)).le]

end
end Astra.Square.Scales
