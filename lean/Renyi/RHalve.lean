import Renyi.REarly

/-! # The doubling estimate costs only logarithmic initial information -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℝ}
    {β A g δ : ℝ} {k : ℝ → ℝ} {r N : ℕ}
lemma transmit (hb : 1 < β) (h : Tidy β k A) (hp : P.Full) (hx : Early β k A X r)
    {E : ℝ} (he : NearOptimal P β k X N E) (h2 : 2*r ≤ N) [NeZero r] :
    let Q := (Law.uniform (Fin r)).prod P
    let Y := roll (m := r) β X
    profile P k β X r ≤ profile Q k β Y (2*r) ∧
    profile Q k β Y (2*r) ≤ marginalH Q β Y (2*r) + E + A := by
  intro Q Y
  let U := Law.uniform (Fin r)
  have hr : r ≤ 2*r := by omega
  obtain ⟨h1,h3⟩ := first_profile hb h hx hr P
  constructor
  · apply le_trans _ h1
    rw [← U.const (profile P k β X r)]
    exact U.mono fun i => profile_mono h.pos P β X
      (show r ≤ 2*r - i.val by have := i.isLt; omega)
  refine h3.trans (add_le_add ?_ le_rfl)
  have h4 := U.mono fun i => he (2*r-i.val) (by omega)
  rw [U.add,U.const] at h4
  exact h4.trans (add_le_add (roll_entropy hb hp X hr) le_rfl)

theorem double_time (hb : 1 < β) (h : Tidy β k A) (hg : 0 < g) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hc : Improves β k g δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full →
      ∀ X : Ω → ℝ, Sym P X → Pair X →
      ∀ N : ℕ, Early β k A X N → ∀ E : ℝ, NearOptimal P β k X N E →
      ∀ r : ℕ, 0 < r → 2*r ≤ N →
        g * profile P k β X r ≤ g/16 * profile P k β X (2*r) + (C+E+2*log N) := by
  obtain ⟨J,hJ,hmain⟩ := hc (δ*g/64) (by positivity)
  have ha := h.apos
  have hA : 0 < A := by linarith
  have h6 : 0 ≤ log 6 := log_nonneg (by norm_num)
  refine ⟨g/16*A+A+J+2*log 6,by positivity,?_⟩
  intro Ω _ P hp X hs hpair N hearly E he r hr hN
  have hx := hearly.mono (show r ≤ N by omega)
  let : NeZero r := ⟨hr.ne'⟩
  let U := Law.uniform (Fin r)
  let Q := U.prod P
  let Y := roll (m := r) β X
  let K := profile P k β X (2*r) + A
  have hK : 1 ≤ K := by unfold K; linarith [profile_pos h.pos P β X (2*r)]
  obtain ⟨m,hm,hm',hcap,hslope⟩ := count_copies hd hd' hr hK hg
  have huse : m = 1 ∨ ∀ j ≤ 2*r, m * Q.E (costs k β Y j) ≤ δ := by
    rcases hcap with hcap|hcap
    · exact Or.inl hcap
    exact Or.inr fun j hj => (mul_le_mul_of_nonneg_left
      (first_level (m := r) hb h P hx (2*r) j hj) (Nat.cast_nonneg m)).trans hcap
  have h1 := hmain (2*r) m Q (U.prod_full P Law.uniform_full hp) Y
    (roll_sym β hs U) hm hm' huse
  obtain ⟨h2,h3⟩ := transmit hb h hp hx he hN
  have h4 : g * profile P k β X r ≤ g * profile Q k β Y (2*r) :=
    mul_le_mul_of_nonneg_left h2 hg.le
  change profile Q k β Y (2*r) ≤ marginalH Q β Y (2*r) + E + A at h3
  unfold K at hslope
  have h5 : first Q Y ≤ log 6 + log r := roll_count hb hp hpair
  have h6' := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ N by exact_mod_cast (show r ≤ N by omega))
  linarith only [h1,h3,h4,hslope,h5,h6']

end
end Astra.Translate
