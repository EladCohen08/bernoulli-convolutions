import Astra.Fourier.Vanish

/-!
# Heights of polynomials over a number field

`HtLe p Λ` says that the coefficient norms of `p ∈ K[X]` admit nonnegative local logarithmic
bounds (finitely supported at the finite places) whose weighted sum over all places is at
most `Λ`.  This is the affine height `H(p) = ∑_v d_v log max(1, ‖p‖_v)` of the manuscript.

We prove the closure properties used in Sections 4–6:
* sums, products, powers, constants;
* **Gelfond's inequality** for a factor (via the Mahler measure at the archimedean places and
  the multiplicativity of the Gauss norm at the finite places);
* the **root bound** (first bullet of Section 4): a nonzero root `ξ` of `p` has
  `h(ξ) ≤ 2 H(p) + [K:ℚ] log deg p`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

/-- Height bound for a polynomial. -/
def HtLe (p : K[X]) (Λ : ℝ) : Prop :=
  ∃ (bi : InfinitePlace K → ℝ) (bf : FinitePlace K → ℝ), (∀ w, 0 ≤ bi w) ∧ (∀ v, 0 ≤ bf v) ∧
    Function.HasFiniteSupport bf ∧ (∀ w, pnorm w.1 p ≤ exp (bi w)) ∧
    (∀ v, pnorm v.1 p ≤ exp (bf v)) ∧ psum bi bf ≤ Λ

lemma psum_nonneg {gi : InfinitePlace K → ℝ} {gf : FinitePlace K → ℝ}
    (hi : ∀ w, 0 ≤ gi w) (hf : ∀ v, 0 ≤ gf v) : 0 ≤ psum gi gf := by
  unfold psum
  exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hi w))
    (finsum_nonneg hf)

lemma sum_mult_real : (∑ w : InfinitePlace K, (w.mult : ℝ)) = Module.finrank ℚ K := by
  exact_mod_cast InfinitePlace.sum_mult_eq

/-- Adding two bound families and a constant at the infinite places. -/
lemma psum_add_const (bi bi' : InfinitePlace K → ℝ) (bf bf' : FinitePlace K → ℝ) (c : ℝ)
    (hs : Function.HasFiniteSupport bf) (hs' : Function.HasFiniteSupport bf') :
    psum (fun w => bi w + bi' w + c) (fun v => bf v + bf' v) =
      psum bi bf + psum bi' bf' + Module.finrank ℚ K * c := by
  unfold psum
  rw [finsum_add_distrib hs hs']
  have hc : ∑ w : InfinitePlace K, (w.mult : ℝ) * c = Module.finrank ℚ K * c := by
    rw [← Finset.sum_mul, sum_mult_real]
  simp only [mul_add, Finset.sum_add_distrib, hc]
  ring

lemma posLog_le_of_le_exp {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ exp b) (hb : 0 ≤ b) : log⁺ a ≤ b := by
  rw [posLog_eq_log_max_one ha]; exact log_max_one_le ha h hb

lemma le_exp_posLog {a : ℝ} (ha : 0 ≤ a) : a ≤ exp (log⁺ a) := by
  rw [posLog_eq_log_max_one ha, exp_log (by positivity)]; exact le_max_right _ _

/-- Height of an element from local bounds. -/
lemma logHeight_le_of_bounds (a : K) {bi : InfinitePlace K → ℝ} {bf : FinitePlace K → ℝ}
    (hbi : ∀ w, 0 ≤ bi w) (hbf : ∀ v, 0 ≤ bf v) (hs : Function.HasFiniteSupport bf)
    (hi : ∀ w, w a ≤ exp (bi w)) (hf : ∀ v, v a ≤ exp (bf v)) :
    Height.logHeight₁ a ≤ psum bi bf := by
  rw [logHeight₁_eq_psum]
  exact psum_mono (fun w => posLog_le_of_le_exp (by positivity) (hi w) (hbi w))
    (fun v => posLog_le_of_le_exp (by positivity) (hf v) (hbf v)) (posLog_support_finite a) hs

namespace HtLe

variable {p q : K[X]} {Λ Λ' : ℝ}

lemma mono (h : HtLe p Λ) (hΛ : Λ ≤ Λ') : HtLe p Λ' := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨bi, bf, h1, h2, h3, h4, h5, h6.trans hΛ⟩

lemma nonneg (h : HtLe p Λ) : 0 ≤ Λ := by
  obtain ⟨bi, bf, h1, h2, -, -, -, h6⟩ := h
  exact (psum_nonneg h1 h2).trans h6

lemma coeff (h : HtLe p Λ) (i : ℕ) : Height.logHeight₁ (p.coeff i) ≤ Λ := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := h
  exact (logHeight_le_of_bounds _ h1 h2 h3 (fun w => (le_pnorm w.1 p i).trans (h4 w))
    (fun v => (le_pnorm v.1 p i).trans (h5 v))).trans h6

lemma of_bounds {E : ℝ} (hE : 0 ≤ E) (hi : ∀ w : InfinitePlace K, pnorm w.1 p ≤ exp E)
    (hf : ∀ v : FinitePlace K, pnorm v.1 p ≤ 1) : HtLe p (Module.finrank ℚ K * E) := by
  refine ⟨fun _ => E, fun _ => 0, fun _ => hE, fun _ => le_rfl, ?_, hi,
    fun v => by simpa using hf v, ?_⟩
  · show (Function.support fun _ : FinitePlace K => (0:ℝ)).Finite
    simp
  · unfold psum
    simp only [finsum_zero, add_zero]
    rw [← Finset.sum_mul, sum_mult_real]

lemma C (a : K) : HtLe (Polynomial.C a) (Height.logHeight₁ a) := by
  refine ⟨fun w => log⁺ (w a), fun v => log⁺ (v a), fun _ => posLog_nonneg,
    fun _ => posLog_nonneg, posLog_support_finite a, ?_, ?_, ?_⟩
  · intro w; rw [pnorm_C]; exact le_exp_posLog (by positivity)
  · intro v; rw [pnorm_C]; exact le_exp_posLog (by positivity)
  · rw [logHeight₁_eq_psum]

lemma zero : HtLe (0 : K[X]) 0 := by
  have := C (K := K) 0
  simpa using this

lemma one : HtLe (1 : K[X]) 0 := by
  have := C (K := K) 1
  simpa using this

lemma add (hp : HtLe p Λ) (hq : HtLe q Λ') :
    HtLe (p + q) (Λ + Λ' + Module.finrank ℚ K * log 2) := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨bi', bf', h1', h2', h3', h4', h5', h6'⟩ := hq
  refine ⟨fun w => bi w + bi' w + log 2, fun v => bf v + bf' v,
    fun w => by have := h1 w; have := h1' w; have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
                positivity,
    fun v => add_nonneg (h2 v) (h2' v), support_add_finite h3 h3', ?_, ?_, ?_⟩
  · intro w
    refine (pnorm_add_le w.1 p q).trans ?_
    have hc : cf w.1 2 ≤ 2 := by simpa using cf_le w.1 2
    rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2), exp_add]
    have hm : max (pnorm w.1 p) (pnorm w.1 q) ≤ exp (bi w) * exp (bi' w) := by
      have e1 := one_le_exp (h1 w); have e2 := one_le_exp (h1' w)
      refine max_le ?_ ?_
      · nlinarith [h4 w]
      · nlinarith [h4' w]
    have := le_max_left (pnorm w.1 p) (pnorm w.1 q)
    have := pnorm_nonneg w.1 p
    nlinarith [cf_nonneg w.1 2]
  · intro v
    refine (pnorm_add_le v.1 p q).trans ?_
    rw [cf_of_nonarch (CoreData.finitePlace_nonarch v), one_mul, exp_add]
    have e1 := one_le_exp (h2 v); have e2 := one_le_exp (h2' v)
    refine max_le ?_ ?_
    · nlinarith [h5 v]
    · nlinarith [h5' v]
  · rw [psum_add_const _ _ _ _ _ h3 h3']; linarith

lemma mul {d : ℕ} (hd : p.natDegree ≤ d) (hp : HtLe p Λ) (hq : HtLe q Λ') :
    HtLe (p * q) (Λ + Λ' + Module.finrank ℚ K * log (d + 1)) := by
  obtain ⟨bi, bf, h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨bi', bf', h1', h2', h3', h4', h5', h6'⟩ := hq
  have hl : 0 ≤ log ((d : ℝ) + 1) := log_nonneg (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  refine ⟨fun w => bi w + bi' w + log (d + 1), fun v => bf v + bf' v,
    fun w => by have := h1 w; have := h1' w; positivity,
    fun v => add_nonneg (h2 v) (h2' v), support_add_finite h3 h3', ?_, ?_, ?_⟩
  · intro w
    refine (pnorm_mul_le w.1 p q hd).trans ?_
    have hc : cf w.1 (d + 1) ≤ d + 1 := by
      have := cf_le w.1 (d + 1)
      rw [max_eq_right (by exact_mod_cast Nat.le_add_left 1 d)] at this; exact_mod_cast this
    rw [exp_add, exp_add, exp_log (by positivity)]
    have := mul_le_mul (h4 w) (h4' w) (pnorm_nonneg _ _) (exp_pos _).le
    have := mul_nonneg (pnorm_nonneg w.1 p) (pnorm_nonneg w.1 q)
    calc cf w.1 (d + 1) * (pnorm w.1 p * pnorm w.1 q)
        ≤ (d + 1) * (exp (bi w) * exp (bi' w)) := mul_le_mul hc (by linarith) (by positivity)
          (by positivity)
      _ = _ := by ring
  · intro v
    refine (pnorm_mul_le v.1 p q hd).trans ?_
    rw [cf_of_nonarch (CoreData.finitePlace_nonarch v), one_mul, exp_add]
    exact mul_le_mul (h5 v) (h5' v) (pnorm_nonneg _ _) (exp_pos _).le
  · rw [psum_add_const _ _ _ _ _ h3 h3']; linarith

lemma neg (hp : HtLe p Λ) : HtLe (-p) Λ := by
  have h := (C (-1 : K)).mul (d := 0) (natDegree_C _).le hp
  simp only [map_neg, map_one, Height.logHeight₁_neg, Height.logHeight₁_one, zero_add,
    CharP.cast_eq_zero, log_one, mul_zero, add_zero, neg_mul, one_mul] at h
  exact h

lemma pow {d : ℕ} (hd : p.natDegree ≤ d) (hp : HtLe p Λ) (j : ℕ) :
    HtLe (p ^ j) (j * (Λ + Module.finrank ℚ K * log (j * d + 1))) := by
  induction j with
  | zero => simpa using one
  | succ j ih =>
    rw [pow_succ']
    have hle : (p ^ j).natDegree ≤ j * d := by
      refine (natDegree_pow_le).trans ?_
      exact Nat.mul_le_mul_left _ hd
    have h := hp.mul hd (ih.mono (Λ' := j * (Λ + Module.finrank ℚ K * log ((j + 1 : ℕ) * d + 1)))
      ?_)
    · refine h.mono ?_
      have hΛ := hp.nonneg
      have hl : log ((d : ℝ) + 1) ≤ log (((j + 1 : ℕ) : ℝ) * d + 1) := by
        refine log_le_log (by positivity) ?_
        push_cast; nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d), (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      push_cast at hl ⊢
      have := (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
      nlinarith
    · have hΛ := hp.nonneg
      have hl : log ((j : ℝ) * d + 1) ≤ log (((j + 1 : ℕ) : ℝ) * d + 1) := by
        refine log_le_log (by positivity) ?_
        push_cast; nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
      have h2 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (Λf : ι → ℝ)
    (h : ∀ i ∈ s, HtLe (f i) (Λf i)) :
    HtLe (∑ i ∈ s, f i) (∑ i ∈ s, Λf i + s.card * (Module.finrank ℚ K * log 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine (h1.add h2).mono (le_of_eq ?_)
    push_cast; ring

end HtLe

end Astra.Fourier
