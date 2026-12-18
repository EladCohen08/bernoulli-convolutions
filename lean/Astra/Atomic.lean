import Astra.BellLower

/-! # Integration rules for the finite laws used in the prefix estimates -/
open MeasureTheory Filter Finset Real
namespace Astra.Information
noncomputable section

inductive Atomic : TestLaw → Prop
  | zero : Atomic 0
  | point (x) : Atomic (atom x)
  | add {F G} : Atomic F → Atomic G → Atomic (F+G)
  | scale {F} {a : ℝ} : 0 ≤ a → Atomic F → Atomic (a • F)

variable {I : Set ℝ} {k : ℕ} {F : TestLaw}
lemma Atomic.translate (h : Atomic F) (l : ℝ) :
    Atomic (Astra.Information.translate l F) := by
  induction h with
  | point x => exact .point (x+l)
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | scale ha _ h => exact .scale ha h

lemma Mixture.atomic (h : Mixture I k F) : Atomic F := by
  induction h with
  | point x => exact .point x
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | scale ha _ h => exact .scale ha h
  | shift x _ h => exact h.translate x
  | @step _ F x y _ _ h =>
    have he : fair x y F = (1/2:ℝ) • (translate x F + translate y F) := by
      ext f; simp [fair]; ring
    rw [he]
    exact .scale (by norm_num) (.add (h.translate x) (h.translate y))

lemma prefix_atomic {p : ℝ} (hp : 0 < p) (hp' : p < 1) (lam : ℝ) (n : ℕ) :
    Atomic (prefixLaw hp hp' lam n) := by
  unfold prefixLaw Tensor.Law.mean
  induction (univ : Finset (Fin n → Bool)) using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact .add (.scale ((coin n p hp hp').wt_nonneg x) (.point (value n lam x))) ih

namespace Atomic

lemma mono (h : Atomic F) {f g : ℝ → ℝ} (he : ∀ x, f x ≤ g x) : F f ≤ F g := by
  induction h with
  | point x => exact he x
  | zero => exact le_rfl
  | add _ _ h g => exact add_le_add h g
  | scale ha _ h => exact mul_le_mul_of_nonneg_left h ha

lemma positive (h : Atomic F) {f : ℝ → ℝ} (he : ∀ x, 0 ≤ f x) : 0 ≤ F f := by
  induction h with
  | point x => exact he x
  | zero => exact le_rfl
  | add _ _ h g => exact add_nonneg h g
  | scale ha _ h => exact mul_nonneg ha h

lemma linear (h : Atomic F) (a b : ℝ) (f g : ℝ → ℝ) :
    F (fun x => a*f x + b*g x) = a*F f + b*F g := by
  induction h with
  | point => rfl
  | zero => simp
  | add _ _ h g => simp only [Pi.add_apply,h,g]; ring
  | scale ha _ h => simp only [Pi.smul_apply,smul_eq_mul,h]; ring

lemma const_mul (h : Atomic F) (a : ℝ) (f : ℝ → ℝ) :
    F (fun x => a*f x) = a*F f := by simpa using h.linear a 0 f f

lemma integrate (h : Atomic F) (f : ℝ → ℝ → ℝ) (hi : ∀ t, Integrable (fun x => f x t)) :
    Integrable (fun x => F (f x)) ∧ (∫ x, F (f x)) = F (fun t => ∫ x, f x t) := by
  induction h with
  | point x => exact ⟨hi x,rfl⟩
  | zero => simp
  | add _ _ h g =>
    refine ⟨h.1.add g.1,?_⟩
    simp only [Pi.add_apply,integral_add h.1 g.1,h.2,g.2]
  | @scale F a _ _ h =>
    refine ⟨h.1.const_mul a,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h.2]

end Atomic

def smear (F : TestLaw) (u : ℝ → ℝ) (s x : ℝ) := s⁻¹ * F (testAt x s u)

lemma smear_integral (h : Atomic F) {u : ℝ → ℝ} (hu : Integrable u)
    {s : ℝ} (hs : 0 < s) :
    Integrable (smear F u s) ∧ (∫ x, smear F u s x) = (∫ x, u x) * F 1 := by
  have hi := h.integrate (fun x => testAt x s u)
    (fun t => ((integrable_comp_div_iff _ hs.ne').mpr hu).comp_sub_right t)
  refine ⟨hi.1.const_mul _,?_⟩
  unfold smear
  rw [integral_const_mul,hi.2]
  simp only [testAt,integral_sub_right_eq_self (fun x => u (x/s)),Measure.integral_comp_div,
    abs_of_pos hs, smul_eq_mul]
  have hh := h.const_mul (s * ∫ x, u x) 1
  simp only [Pi.one_apply,mul_one] at hh
  rw [hh,← mul_assoc,inv_mul_cancel_left₀ hs.ne']

end
end Astra.Information
#print axioms Astra.Information.smear_integral
