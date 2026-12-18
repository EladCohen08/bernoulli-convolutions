import Renyi.SqCompare

/-! # A finite realization of the score by a symmetric random difference -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β : ℝ} {k : ℝ → ℝ} {m n : ℕ}
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
variable {X : Ω → ℝ} {Y : Γ → ℝ}

structure Realizes (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (P : Law Ω) (X : Ω → ℝ) : Prop where
  support : ∀ x, |X x| ≤ 1/8
  real : ∀ t, P.E (fun x => cos (t*X x)) = score β k n t
  imag : ∀ t, P.E (fun x => sin (t*X x)) = 0

def smallPr (P : Law Ω) (X : Ω → ℝ) (R z : ℝ) :=
  P.pr (fun x => R*|X x-z| ≤ 1/8)

lemma smallPr_eq (P : Law Ω) (X : Ω → ℝ) (R z : ℝ) :
    smallPr P X R z = P.closeMass (fun _ => 1) X R z := by simp [smallPr,Law.pr,Law.closeMass]

def Represents (β : ℝ) (k : ℝ → ℝ) :=
  ∀ n, ∃ (Ω : Type) (_ : Fintype Ω) (P : Law Ω) (X : Ω → ℝ), Realizes β k n P X

namespace Realizes

lemma gate (h : Realizes β k n P X) (hb : 1 < β) (z : ℝ) :
    β^n * P.pr (fun x => β^n*|X x-z| ≤ 1) ≤ 2 * mass β k n := by
  let F := fun _ : Ω => (1:ℝ)
  have hw (i : ℤ) : P.wave F (fun x => X x-z) i ≤ score β k n i := by
    simp only [Law.wave,F,one_mul,mul_sub,cos_sub]
    rw [P.add,P.mul',P.mul',h.real,h.imag,zero_mul,add_zero]
    exact mul_le_of_le_one_right (score_pos ..).le (cos_le_one _)
  simpa only [F,one_mul,Law.pr,mass] using P.lower_gate (one_le_pow₀ hb.le)
    (fun _ => zero_le_one) _ (fun i => (score_pos β k n i).le) hw

lemma small (h : Realizes β k n P X) (hb : 1 < β) (z : ℝ) :
    smallPr P X (β^n) z ≤ 2 * mass β k n / β^n := by
  have h0 : 0 < β := by linarith
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (h.gate hb z)
  exact mul_le_mul_of_nonneg_left (P.mono fun x => flag_mono (by intro he; linarith))
    (by positivity)

lemma upper (h : Realizes β k n P X) (hb : 1 < β) {p : ℝ} (hp : 0 ≤ p)
    (hh : ∀ z, smallPr P X (β^n) z ≤ p)
    (z : ℝ) (s : Finset ℤ) (hi : ∀ i ∈ s, |(i:ℝ)-z| ≤ 12*β^n) :
    ∑ i ∈ s, score β k n i ≤ windowC * β^n * p := by
  let F := fun _ : Ω => (1:ℝ)
  have hw (i : ℤ) : P.wave F X i = score β k n i := by simp [Law.wave,F,h.real]
  simp_rw [← hw]
  apply P.upper_window (one_le_pow₀ hb.le) (fun _ => zero_le_one)
    (fun x _ => (h.support x).trans (by norm_num))
    (fun i => (hw i).symm ▸ (score_pos β k n i).le) hp _ z s hi
  exact fun z => (smallPr_eq _ _ _ _).symm.trans_le (hh z)

lemma upper_mass (h : Realizes β k n P X) (hb : 1 < β) {p : ℝ} (hp : 0 ≤ p)
    (hh : ∀ z, smallPr P X (β^n) z ≤ p) :
    mass β k n ≤ windowC * β^n * p :=
  h.upper hb hp hh 0 _ fun i hi => by
    rw [sub_zero]
    exact (frame_mem.mp hi).trans (by linarith [one_le_pow₀ hb.le (n := n)])

lemma join (h : Realizes β k m P X) (g : Realizes β k n Q Y)
    (hs : ∀ x y, |X x + β⁻¹^m*Y y| ≤ 1/8) :
    Realizes β k (m+n) (P.prod Q) (fun w => X w.1 + β⁻¹^m*Y w.2) := by
  refine ⟨fun w => hs _ _,fun t => ?_,fun t => ?_⟩
  · rw [Law.prod_E,score_split]
    simp only [mul_add,show ∀ y, t * (β⁻¹^m*Y y) = β⁻¹^m*t*Y y by intro y; ring,
      cos_add,Q.sub,Q.mul,g.real,g.imag,mul_zero,sub_zero,P.mul',h.real]
  rw [Law.prod_E]
  simp only [mul_add,show ∀ y, t * (β⁻¹^m*Y y) = β⁻¹^m*t*Y y by intro y; ring,
    sin_add,Q.add,Q.mul,g.real,g.imag,mul_zero,add_zero,P.mul',h.imag,zero_mul]

end Realizes

theorem Represents.wide (h : Represents β k) (hb : 1 < β) : Wide β k (2*windowC) := by
  intro n z s hi
  obtain ⟨Ω,inst,P,X,hx⟩ := h n
  have h0 : 0 < β := by linarith
  refine (hx.upper hb (div_nonneg (mul_nonneg (by norm_num) (mass_pos h0 _ _).le)
    (by positivity)) (hx.small hb) z s hi).trans_eq ?_
  field_simp

end
end Astra.Square
