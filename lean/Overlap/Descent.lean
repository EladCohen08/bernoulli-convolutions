import Overlap.Offsets

/-! # Finding the two steps
Starting at a, apply x ↦ a(x-1) until x ≤ 1. Two elementary norm
inequalities rule out landing at 1 when there is another expanding
conjugate. -/
namespace Astra.Overlap.Offset
noncomputable section
variable {a B x r : ℝ} {z w s : ℂ}

/-- A zero at the second evaluation is a zero at the first.
A conjugate pair has this property in either direction. -/
def Faithful (a : ℝ) (z : ℂ) := ∀ x, Offset a z x 0 → x = 0

lemma one (hf : Faithful a z) (h : Offset a z x w) (hw : w = 1) (ha : 1 < a) :
    x = 1 := by
  have e := h.step 0 1 (.inl rfl) (.inr rfl)
  simp only [hw,Complex.ofReal_zero,Complex.ofReal_one,add_zero,sub_self,mul_zero] at e
  have h' := hf _ e
  rcases mul_eq_zero.mp h' with h' | h' <;> linarith

private def Inv (a : ℝ) (z : ℂ) (x : ℝ) (w : ℂ) :=
  (a ≤ ‖z‖ ∧ x < ‖w‖) ∨
  (‖z‖ ≤ a ∧ ‖z‖ - (‖z‖-1)*x < ‖z - (z-1)*w‖)

private lemma first (ha : 1 < a) (hz : 1 < ‖z‖) (hne : z ≠ (a:ℂ)) :
    Inv a z (a*(a-1)) (z*(z-1)) := by
  rcases lt_or_ge a ‖z‖ with h|h
  · left
    rw [norm_mul]
    have hh := norm_sub_norm_le z 1
    rw [norm_one] at hh
    exact ⟨h.le,by nlinarith⟩
  right
  have hr : z.re < a := by
    by_contra! hr
    have h1 := Complex.re_le_norm z
    have h2 : z.re = a := by linarith
    have h3 : ‖z‖ = a := by linarith
    have h4 := Complex.sq_norm z
    rw [Complex.normSq_apply, h2,h3] at h4
    exact hne (Complex.ext (by simp [h2]) (by simp; nlinarith))
  have ht := Complex.re_le_norm (2-z)
  simp only [Complex.sub_re, Complex.re_ofNat] at ht
  have hi : ‖z‖ - (‖z‖-1)*a < ‖z - (z-1)*z‖ := by
    rw [show z - (z-1)*z = z*(2-z) by ring,norm_mul]
    nlinarith [Complex.re_le_norm z, mul_lt_mul_of_pos_left (hr.trans_le le_rfl) (by linarith : 0 < ‖z‖ - 1)]
  rw [show z - (z-1)*(z*(z-1)) = z*(z-(z-1)*z) by ring,norm_mul]
  exact ⟨h,by nlinarith [mul_lt_mul_of_pos_left hi (by linarith : 0 < ‖z‖),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr ha.le)) (sub_nonneg.mpr h)]⟩

private lemma advance (hz : 1 < ‖z‖) (hx : 1 < x) (h : Inv a z x w) :
    Inv a z (a*(x-1)) (z*(w-1)) := by
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · left
    rw [norm_mul]
    have hh := norm_sub_norm_le w 1
    rw [norm_one] at hh
    exact ⟨h, by nlinarith⟩
  right
  rw [show z - (z-1)*(z*(w-1)) = z*(z-(z-1)*w) by ring,norm_mul]
  exact ⟨h,by nlinarith [mul_lt_mul_of_pos_left e (by linarith : 0 < ‖z‖),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr h)]⟩

private lemma small (ha : 1 < a) (ha' : a < 2) (hz : 1 < ‖z‖)
    (hne : z ≠ (a:ℂ)) (hf : ∀ w, Offset a z 1 w → w = 1) :
    ∃ r s, Offset a z r s ∧ 0 < r ∧ r < 1 := by
  let d := a*(2-a)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  have aux (n : ℕ) (x : ℝ) (w : ℂ) (ho : Offset a z x w)
      (hx : 0 < x) (hx' : x ≤ a) (hk : x < 1 + n*d) (h : Inv a z x w) :
      ∃ r s, Offset a z r s ∧ 0 < r ∧ r < 1 := by
    induction n generalizing x w with
    | zero => exact ⟨x,w,ho,hx,by simpa using hk⟩
    | succ n ih =>
      rcases lt_trichotomy x 1 with he|he|he
      · exact ⟨x,w,ho,hx,he⟩
      · subst x
        have hw := hf _ ho
        subst w
        simp [Inv] at h
      have ho' := ho.step 0 1 (.inl rfl) (.inr rfl)
      simp only [Complex.ofReal_zero,Complex.ofReal_one,add_zero] at ho'
      have hdec : a*(x-1) ≤ x-d := by unfold d; nlinarith
      rw [Nat.cast_succ] at hk
      exact ih _ _ ho' (by nlinarith) (by linarith) (by linarith) (advance hz he h)
  obtain ⟨n,hn⟩ := exists_nat_gt ((a*(a-1)-1)/d)
  rw [div_lt_iff₀ hd] at hn
  have ho := (zero (a := a) (z := z)).step 1 0 (.inr rfl) (.inl rfl)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_add,sub_zero,mul_one] at ho
  have h := ho.step 0 1 (.inl rfl) (.inr rfl)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,add_zero] at h
  exact aux n _ _ h (by nlinarith) (by nlinarith) (by linarith) (first ha hz hne)

/-- Every expanding conjugate gives unbounded images on the open window.
The hypotheses on evaluations are consequences of conjugacy. -/
theorem unbounded (ha : 1 < a) (ha' : a < 2) (hb : a < B) (he : a*(B-1) = B)
    (hz : 1 < ‖z‖) (hne : z ≠ (a:ℂ)) (hf : Faithful a z)
    (hf' : ∀ w, Offset a z 1 w → w = 1) (C : ℝ) :
    ∃ t v, Offset a z t v ∧ |t| < B ∧ C < ‖v‖ := by
  obtain ⟨r,s,ho,hr,hr'⟩ := small ha ha' hz hne hf'
  by_cases h : r + a*r < B
  · exact walk ha hb he hz hne hr h (fun e => hr.ne' (hf _ (e ▸ ho))) ho C
  have ho' := ho.neg.step 1 0 (.inr rfl) (.inl rfl)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,sub_zero] at ho'
  have hr0 : 0 < a*(-r+1) := by nlinarith
  have hlt : a*(-r+1) + a*(a*(-r+1)) < B := by
    nlinarith [mul_lt_mul_of_pos_left (show a < r + a*r by linarith) (by linarith : 0 < a)]
  exact walk ha hb he hz hne hr0 hlt (fun e => hr0.ne' (hf _ (e ▸ ho'))) ho' C

end
end Astra.Overlap.Offset
#print axioms Astra.Overlap.Offset.unbounded
