import Mathlib

/-!
# Sums over places and the Liouville inequality

For a number field `K` we sum a pair of functions over all places: the infinite places with
their multiplicity (`d_v`) and the finite places as a `finsum`.  The product formula gives
`psum (log |x|) = 0` for `x ≠ 0`, hence the Liouville inequality: any family of local upper
bounds for `log |x|_v`, finitely supported at the finite places, has nonnegative total.
-/

noncomputable section

open NumberField Real

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

/-- Weighted sum over all places of `K`. -/
def psum (gi : InfinitePlace K → ℝ) (gf : FinitePlace K → ℝ) : ℝ :=
  ∑ w, (w.mult : ℝ) * gi w + ∑ᶠ v, gf v

lemma finitePlace_log_support_finite {x : K} (hx : x ≠ 0) :
    Function.HasFiniteSupport (fun v : FinitePlace K => log (v x)) := by
  have h := FinitePlace.hasFiniteMulSupport (K := K) hx
  refine Set.Finite.subset h ?_
  intro v hv
  simp only [Function.mem_support, ne_eq] at hv
  simp only [Function.mem_mulSupport, ne_eq]
  intro h1; exact hv (by rw [h1, log_one])

/-- The product formula in logarithmic form. -/
theorem psum_log_eq_zero {x : K} (hx : x ≠ 0) :
    psum (fun w => log (w x)) (fun v => log (v x)) = 0 := by
  have hpf := prod_abs_eq_one (K := K) hx
  have hfin := FinitePlace.hasFiniteMulSupport (K := K) hx
  have hposi : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hposf : ∀ v : FinitePlace K, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have h1 : 0 < ∏ w : InfinitePlace K, w x ^ w.mult :=
    Finset.prod_pos (fun w _ => pow_pos (hposi w) _)
  have h2 : 0 < ∏ᶠ v : FinitePlace K, v x :=
    (pos_iff_pos_of_mul_pos (hpf ▸ one_pos)).mp h1
  have hlog := congrArg log hpf
  rw [log_one, log_mul h1.ne' h2.ne', log_prod (fun w _ => (pow_pos (hposi w) _).ne')] at hlog
  rw [Real.log_finprod (fun v => hposf v)] at hlog
  simp only [log_pow] at hlog
  simpa [psum] using hlog

lemma psum_mono {gi gi' : InfinitePlace K → ℝ} {gf gf' : FinitePlace K → ℝ}
    (hi : ∀ w, gi w ≤ gi' w) (hf : ∀ v, gf v ≤ gf' v)
    (hs : Function.HasFiniteSupport gf) (hs' : Function.HasFiniteSupport gf') :
    psum gi gf ≤ psum gi' gf' := by
  unfold psum
  gcongr with w
  · exact hi w
  · exact finsum_le_finsum hs hs' hf

/-- The Liouville inequality. -/
theorem liouville {x : K} (hx : x ≠ 0) {gi : InfinitePlace K → ℝ} {gf : FinitePlace K → ℝ}
    (hi : ∀ w, log (w x) ≤ gi w) (hf : ∀ v, log (v x) ≤ gf v)
    (hs : Function.HasFiniteSupport gf) : 0 ≤ psum gi gf := by
  rw [← psum_log_eq_zero hx]
  exact psum_mono hi hf (finitePlace_log_support_finite hx) hs

lemma psum_add (gi gi' : InfinitePlace K → ℝ) (gf gf' : FinitePlace K → ℝ)
    (hs : Function.HasFiniteSupport gf) (hs' : Function.HasFiniteSupport gf') :
    psum (gi + gi') (gf + gf') = psum gi gf + psum gi' gf' := by
  unfold psum
  simp only [Pi.add_apply]
  rw [finsum_add_distrib hs hs']
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma psum_smul (c : ℝ) (gi : InfinitePlace K → ℝ) (gf : FinitePlace K → ℝ) :
    psum (c • gi) (c • gf) = c * psum gi gf := by
  unfold psum
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, mul_finsum]
  congr 1
  refine Finset.sum_congr rfl (fun w _ => by ring)

lemma psum_zero : psum (0 : InfinitePlace K → ℝ) (0 : FinitePlace K → ℝ) = 0 := by
  simp [psum]

lemma support_add_finite {gf gf' : FinitePlace K → ℝ}
    (hs : Function.HasFiniteSupport gf) (hs' : Function.HasFiniteSupport gf') :
    Function.HasFiniteSupport (gf + gf') :=
  Set.Finite.subset (Set.Finite.union hs hs') (Function.support_add _ _)

lemma support_smul_finite (c : ℝ) {gf : FinitePlace K → ℝ}
    (hs : Function.HasFiniteSupport gf) : Function.HasFiniteSupport (c • gf) :=
  Set.Finite.subset hs (Function.support_const_smul_subset c gf)

/-- The logarithmic Weil height as a place sum. -/
lemma logHeight₁_eq_psum (x : K) :
    Height.logHeight₁ x = psum (fun w => log⁺ (w x)) (fun v => log⁺ (v x)) := by
  rw [NumberField.logHeight₁_eq]; rfl

lemma posLog_support_finite (x : K) :
    Function.HasFiniteSupport (fun v : FinitePlace K => log⁺ (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp only [map_zero, Real.posLog_zero]
    show (Function.support fun _ : FinitePlace K => (0:ℝ)).Finite
    simp
  refine Set.Finite.subset (finitePlace_log_support_finite hx) ?_
  intro v hv
  simp only [Function.mem_support, ne_eq] at hv ⊢
  intro h; apply hv; simp [Real.posLog, h]

/-- Sum of `log |x|_v` over places: zero; hence `∑ log⁺|x| = ∑ log⁺|x⁻¹|`. -/
lemma logHeight₁_inv' (x : K) : Height.logHeight₁ x⁻¹ = Height.logHeight₁ x :=
  Height.logHeight₁_inv x

end Astra.Fourier
