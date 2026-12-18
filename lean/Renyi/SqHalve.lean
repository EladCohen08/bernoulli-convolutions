import Renyi.SqInflate

/-! # A finite recursive bound for the profile of a near-maximizer -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β A g δ : ℝ} {k : ℝ → ℝ} {r N : ℕ}

lemma count_copies (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r)
    {K : ℝ} (hk : 1 ≤ K) (hg : 0 < g) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*r+1 ∧ (m = 1 ∨ m * (K / r) ≤ δ) ∧
      (δ*g/64) * (↑(2*r : ℕ) : ℝ) / m ≤ g/16 * K := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hk' : 0 < K := by linarith
  let u := δ * r / (2*K)
  let t := ⌊u⌋₊
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 : (t:ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : u ≤ r := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_of_le_one_left hr'.le hd').trans
      (le_mul_of_one_le_right hr'.le (by linarith))
  have ht : t ≤ r := by exact_mod_cast h1.trans h3
  refine ⟨t+1,by omega,by omega,?_,?_⟩
  · by_cases h : t = 0
    · exact Or.inl (by omega)
    right
    have hh : (1:ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    unfold u at h1
    rw [le_div_iff₀ (by positivity)] at h1
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ hr']
    linarith only [h1,mul_le_mul_of_nonneg_right hh hk'.le]
  unfold u at h2
  rw [div_lt_iff₀ (by positivity)] at h2
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h2 hg]

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℝ}

def NearOptimal (P : Law Ω) (β : ℝ) (k : ℝ → ℝ) (X : Ω → ℝ) (n : ℕ) (E : ℝ) :=
  ∀ j ≤ n, profile P k β X j ≤ marginalH P β X j + E

lemma shift_transfer (hb : 1 < β) (h : Tidy β k A) (hp : P.Full) (hx : ∀ x, |X x| ≤ 1)
    {E : ℝ} (he : NearOptimal P β k X N E) (h2 : 2*r ≤ N) [NeZero r] :
    let Q := (Law.uniform (Fin r)).prod P
    let Y := roll (m := r) β X
    profile P k β X r ≤ profile Q k β Y (2*r) ∧
    profile Q k β Y (2*r) ≤ marginalH Q β Y (2*r) + E + A := by
  intro Q Y
  let U := Law.uniform (Fin r)
  have hr : r ≤ 2*r := by omega
  obtain ⟨h1,h3⟩ := roll_profile hb h hx hr P
  constructor
  · apply le_trans _ h1
    rw [← U.const (profile P k β X r)]
    exact U.mono fun i => profile_mono h.pos P β X
      (show r ≤ 2*r - i.val by have := i.isLt; omega)
  refine h3.trans (add_le_add ?_ le_rfl)
  have h4 := U.mono fun i => he (2*r-i.val) (by omega)
  rw [U.add,U.const] at h4
  exact h4.trans (add_le_add (roll_entropy hb hp X hr) le_rfl)

theorem halve (hb : 1 < β) (h : Tidy β k A) (hg : 0 < g) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hc : Discount β k g δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full →
      ∀ X : Ω → ℝ, Sym P X → (∀ x, |X x| ≤ 1) →
      ∀ N : ℕ, ∀ E : ℝ, NearOptimal P β k X N E →
      ∀ r : ℕ, 0 < r → 2*r ≤ N →
        g * profile P k β X r ≤ g/16 * profile P k β X (2*r) + (C+E) := by
  obtain ⟨J,hJ,hmain⟩ := hc (δ*g/64) (by positivity)
  have ha := h.apos
  have hA : 0 < A := by linarith
  refine ⟨g/16*A+A+J,by positivity,?_⟩
  intro Ω _ P hp X hs hx N E he r hr hN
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
      (roll_level (m := r) hb h P hx (2*r) j hj) (Nat.cast_nonneg m)).trans hcap
  have h1 := hmain (2*r) m Q (U.prod_full P Law.uniform_full hp) Y
    (roll_sym β hs U) (roll_small hb hx) hm hm' huse
  obtain ⟨h2,h3⟩ := shift_transfer hb h hp hx he hN
  have h4 : g * profile P k β X r ≤ g * profile Q k β Y (2*r) :=
    mul_le_mul_of_nonneg_left h2 hg.le
  change profile Q k β Y (2*r) ≤ marginalH Q β Y (2*r) + E + A at h3
  unfold K at hslope
  linarith only [h1,h3,h4,hslope]

/-- A backward induction turns the doubling estimate into a quadratic
profile bound. The argument is uniform in the slack E. -/
lemma backwards {u : ℕ → ℝ} {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hu : ∀ r, u r ≤ ((r:ℝ)+1)*D)
    (hh : ∀ r : ℕ, 0 < r → 2*r ≤ N → u r ≤ u (2*r) / 16 + C)
    (hr : 0 < r) (hr' : r ≤ N) :
    N * u r ≤ 2 * N * C + 4 * r^2 * D := by
  generalize he : N-r = d
  induction d using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    have h0 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hn : 0 ≤ (N:ℝ) := by positivity
    by_cases h2 : 2*r ≤ N
    · have h3 := ih (N-2*r) (by omega) (r := 2*r) (by omega) h2 rfl
      push_cast at h3
      linarith only [h3,mul_le_mul_of_nonneg_left (hh r hr h2) hn,mul_nonneg hn hc,
        mul_nonneg (sq_nonneg (r:ℝ)) hd]
    have h1 : (N:ℝ) ≤ 2*r := by exact_mod_cast (by omega : N ≤ 2*r)
    have h3 := mul_le_mul h1 (show (r:ℝ)+1 ≤ 2*r by linarith) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (hu r) hn,mul_le_mul_of_nonneg_right h3 hd,
      mul_nonneg hn hc]

end
end Astra.Square
