import Astra.Fourier.Places

/-!
# The algebraic setting: places of `K = ℚ(α)` sorted by the size of `α`

`w0` is the distinguished real place (multiplicity one) with `w0 α > 1`.  We split the places
into `w0`, the set `𝒱` of other places with `|α|_v > 1`, and the places with `|α|_v ≤ 1`, and
compute the three weighted sums of `log |α|_v`:
`1`, `log M - log α`, `-log M`, where `log M = h(α)` is the logarithmic Weil height
(`= ∑_v d_v log⁺|α|_v`).

`liouville_x` is the Liouville inequality in the shape used throughout Sections 4–6: local
bounds `log|z|_v ≤ c·G·(-log|α|_v) + Γ_v` on each class of places (that is, powers of
`x = α^{-G}`), with `-c0·G·log α` at `w0`.
-/

noncomputable section

open NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

lemma posLog_of_one_le' {x : ℝ} (h : 1 ≤ x) : log⁺ x = log x :=
  posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h)

lemma posLog_of_le_one' {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1) : log⁺ x = 0 :=
  (posLog_eq_zero_iff x).mpr (by rw [abs_of_nonneg h0]; exact h)

open Classical in
/-- `log M := h(α)`, the logarithmic Weil height. -/
def logM (α : K) : ℝ := Height.logHeight₁ α

section sums

open Classical

variable (α : K) (w0 : InfinitePlace K)

/-- Indicator of `w0`. -/
def oI (w : InfinitePlace K) : ℝ := if w = w0 then 1 else 0

/-- `log|α|` on `𝒱`, infinite part. -/
def vI (w : InfinitePlace K) : ℝ := if w ≠ w0 ∧ 1 < w α then log (w α) else 0

/-- `log|α|` on `𝒱`, finite part. -/
def vF (v : FinitePlace K) : ℝ := if 1 < v α then log (v α) else 0

/-- `log|α|` where `|α| ≤ 1`, infinite part. -/
def lI (w : InfinitePlace K) : ℝ := if w α ≤ 1 then log (w α) else 0

/-- `log|α|` where `|α| ≤ 1`, finite part. -/
def lF (v : FinitePlace K) : ℝ := if v α ≤ 1 then log (v α) else 0

variable {α}

lemma vF_support (hα : α ≠ 0) : Function.HasFiniteSupport (vF α) := by
  refine Set.Finite.subset (finitePlace_log_support_finite hα) (fun v hv => ?_)
  simp only [Function.mem_support, vF, ne_eq] at hv ⊢
  intro h; apply hv; simp [h]

lemma lF_support (hα : α ≠ 0) : Function.HasFiniteSupport (lF α) := by
  refine Set.Finite.subset (finitePlace_log_support_finite hα) (fun v hv => ?_)
  simp only [Function.mem_support, lF, ne_eq] at hv ⊢
  intro h; apply hv; simp [h]

lemma zero_support : Function.HasFiniteSupport (0 : FinitePlace K → ℝ) := by
  show (Function.support (0 : FinitePlace K → ℝ)).Finite
  simp

lemma psum_oI (hw0 : w0.mult = 1) : psum (oI w0) (0 : FinitePlace K → ℝ) = 1 := by
  simp [psum, oI, hw0]

lemma posLog_eq_split_inf (w : InfinitePlace K) (h0 : 1 < w0 α) :
    log⁺ (w α) = (if w = w0 then log (w0 α) else 0) + vI α w0 w := by
  unfold vI
  by_cases hw : w = w0
  · subst hw; simp [posLog_of_one_le' h0.le]
  · simp only [hw, ite_false, zero_add, ne_eq, not_false_eq_true, true_and]
    split_ifs with h
    · exact posLog_of_one_le' h.le
    · exact posLog_of_le_one' (show 0 ≤ w α from w.1.nonneg α) (not_lt.mp h)

lemma posLog_eq_split_fin (v : FinitePlace K) : log⁺ (v α) = vF α v := by
  unfold vF
  split_ifs with h
  · exact posLog_of_one_le' h.le
  · exact posLog_of_le_one' (show 0 ≤ v α from v.1.nonneg α) (not_lt.mp h)

/-- `∑_{v ∈ 𝒱} d_v log|α|_v = log M - log α`. -/
lemma psum_vI (hw0 : w0.mult = 1) (h0 : 1 < w0 α) :
    psum (vI α w0) (vF α) = logM α - log (w0 α) := by
  have hH := logHeight₁_eq_psum α
  rw [logM, hH]
  unfold psum
  simp_rw [posLog_eq_split_inf w0 _ h0, posLog_eq_split_fin, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [hw0]
  ring

lemma log_eq_split_inf (w : InfinitePlace K) :
    log (w α) = log⁺ (w α) + lI α w := by
  unfold lI
  split_ifs with h
  · rw [posLog_of_le_one' (show 0 ≤ w α from w.1.nonneg α) h, zero_add]
  · rw [posLog_of_one_le' (not_le.mp h).le, add_zero]

lemma log_eq_split_fin (v : FinitePlace K) : log (v α) = log⁺ (v α) + lF α v := by
  unfold lF
  split_ifs with h
  · rw [posLog_of_le_one' (show 0 ≤ v α from v.1.nonneg α) h, zero_add]
  · rw [posLog_of_one_le' (not_le.mp h).le, add_zero]

/-- `∑_{|α|_v ≤ 1} d_v log|α|_v = -log M`. -/
lemma psum_lI (hα : α ≠ 0) :
    psum (lI α) (lF α) = -logM α := by
  have h1 := psum_log_eq_zero hα
  have hsplit : psum (fun w => log (w α)) (fun v => log (v α)) =
      psum (fun w => log⁺ (w α)) (fun v => log⁺ (v α)) + psum (lI α) (lF α) := by
    rw [← psum_add _ _ _ _ (posLog_support_finite α) (lF_support hα)]
    congr 1
    · funext w; exact log_eq_split_inf w
    · funext v; exact log_eq_split_fin v
  rw [h1, ← logHeight₁_eq_psum] at hsplit
  rw [logM]; linarith

end sums

open Classical in
/-- The Liouville inequality with powers of `x = α^{-G}`.  The constants `c0, c1, c2` are the
exponents of `x` used at `w0`, on `𝒱`, and where `|α| ≤ 1` (there `|x| ≥ 1`). -/
theorem liouville_x {α : K} (hα : α ≠ 0) {w0 : InfinitePlace K} (hw0 : w0.mult = 1)
    (h0 : 1 < w0 α) {z : K} (hz : z ≠ 0) (c0 c1 c2 G : ℝ)
    (Γi : InfinitePlace K → ℝ) (Γf : FinitePlace K → ℝ) (hΓ : Function.HasFiniteSupport Γf)
    (hw0z : log (w0 z) ≤ -c0 * G * log (w0 α) + Γi w0)
    (hVi : ∀ w, w ≠ w0 → 1 < w α → log (w z) ≤ c1 * G * (-log (w α)) + Γi w)
    (hLi : ∀ w, w α ≤ 1 → log (w z) ≤ c2 * G * (-log (w α)) + Γi w)
    (hVf : ∀ v : FinitePlace K, 1 < v α → log (v z) ≤ c1 * G * (-log (v α)) + Γf v)
    (hLf : ∀ v : FinitePlace K, v α ≤ 1 → log (v z) ≤ c2 * G * (-log (v α)) + Γf v) :
    0 ≤ -c0 * G * log (w0 α) - c1 * G * (logM α - log (w0 α)) + c2 * G * logM α +
      psum Γi Γf := by
  set gi : InfinitePlace K → ℝ :=
    (-c0 * G * log (w0 α)) • oI w0 + (-c1 * G) • vI α w0 + (-c2 * G) • lI α + Γi
  set gf : FinitePlace K → ℝ :=
    (-c0 * G * log (w0 α)) • (0 : FinitePlace K → ℝ) + (-c1 * G) • vF α + (-c2 * G) • lF α + Γf
  have hsf : Function.HasFiniteSupport gf :=
    support_add_finite (support_add_finite (support_add_finite (support_smul_finite _ zero_support)
      (support_smul_finite _ (vF_support hα))) (support_smul_finite _ (lF_support hα))) hΓ
  have hL := liouville hz (gi := gi) (gf := gf) (fun w => ?_) (fun v => ?_) hsf
  · have hsum : psum gi gf = -c0 * G * log (w0 α) - c1 * G * (logM α - log (w0 α)) +
        c2 * G * logM α + psum Γi Γf := by
      simp only [gi, gf]
      rw [psum_add _ _ _ _ (support_add_finite (support_add_finite
          (support_smul_finite _ zero_support) (support_smul_finite _ (vF_support hα)))
          (support_smul_finite _ (lF_support hα))) hΓ,
        psum_add _ _ _ _ (support_add_finite (support_smul_finite _ zero_support)
          (support_smul_finite _ (vF_support hα))) (support_smul_finite _ (lF_support hα)),
        psum_add _ _ _ _ (support_smul_finite _ zero_support)
          (support_smul_finite _ (vF_support hα)),
        psum_smul, psum_smul, psum_smul, psum_oI w0 hw0, psum_vI w0 hw0 h0, psum_lI hα]
      ring
    linarith
  · simp only [gi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, oI, vI, lI]
    by_cases hw : w = w0
    · subst hw
      simp [not_le.mpr h0]
      linarith [hw0z]
    · by_cases hwα : 1 < w α
      · simp [hw, hwα, not_le.mpr hwα]
        linarith [hVi w hw hwα]
      · simp [hw, hwα, not_lt.mp hwα]
        linarith [hLi w (not_lt.mp hwα)]
  · simp only [gf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vF, lF]
    by_cases hvα : 1 < v α
    · simp [hvα, not_le.mpr hvα]
      linarith [hVf v hvα]
    · simp [hvα, not_lt.mp hvα]
      linarith [hLf v (not_lt.mp hvα)]

end Astra.Fourier
