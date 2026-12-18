import Astra.Pairing

/-! # Finite mixtures and independent fair bits

Laws are given by their action on arbitrary real test functions.
A fair bit translates the same law in two ways, then averages.
An exponential weight z per bit lets us bound the exceptional mass
without first indexing all components of the product mixture.
-/
namespace Astra.Information
noncomputable section
open Finset
abbrev TestLaw := (ℝ → ℝ) → ℝ

def atom (x : ℝ) : TestLaw := fun f => f x
def translate (x : ℝ) (F : TestLaw) : TestLaw := fun f => F (fun t => f (t+x))
def fair (x y : ℝ) (F : TestLaw) : TestLaw :=
  fun f => (translate x F f + translate y F f) / 2

/-- Positive finite mixtures of translates of k independent fair steps. -/
inductive Mixture (I : Set ℝ) : ℕ → TestLaw → Prop
  | zero (k) : Mixture I k 0
  | point (x) : Mixture I 0 (atom x)
  | add {k F G} : Mixture I k F → Mixture I k G → Mixture I k (F + G)
  | scale {k F} {a : ℝ} : 0 ≤ a → Mixture I k F → Mixture I k (a • F)
  | shift {k F} (x) : Mixture I k F → Mixture I k (translate x F)
  | step {k F x y} : |x-y| ∈ I → Mixture I k F → Mixture I (k+1) (fair x y F)

/-- In each component charge its mass times z to the number of fair bits. -/
inductive Weighted (I : Set ℝ) (z : ℝ) : TestLaw → ℝ → Prop
  | zero : Weighted I z 0 0
  | point (x) : Weighted I z (atom x) 1
  | add {F G C D} : Weighted I z F C → Weighted I z G D → Weighted I z (F + G) (C + D)
  | scale {F C} {a : ℝ} : 0 ≤ a → Weighted I z F C → Weighted I z (a • F) (a * C)
  | shift {F C} (x) : Weighted I z F C → Weighted I z (translate x F) C
  | step {F C x y} : |x-y| ∈ I → Weighted I z F C → Weighted I z (fair x y F) (C * z)

variable {I : Set ℝ} {z C : ℝ} {F G : TestLaw}

lemma translate_add (x : ℝ) (F G : TestLaw) :
    translate x (F+G) = translate x F + translate x G := rfl

lemma fair_add (x y : ℝ) (F G : TestLaw) :
    fair x y (F+G) = fair x y F + fair x y G := by
  ext f
  simp only [fair, translate_add, Pi.add_apply]
  ring

lemma Mixture.forget (h : Mixture I 0 F) (x y : ℝ) : Mixture I 0 (fair x y F) := by
  have h' := Mixture.scale (show (0:ℝ) ≤ 1/2 by norm_num)
    (Mixture.add (h.shift x) (h.shift y))
  convert h' using 1
  ext f
  simp [fair]
  ring

lemma Weighted.basic (h : Weighted I z F C) (hz : 0 ≤ z) : Mixture I 0 F ∧ 0 ≤ C := by
  induction h with
  | zero => exact ⟨.zero _,le_rfl⟩
  | point x => exact ⟨.point x,zero_le_one⟩
  | add _ _ hf hg => exact ⟨.add hf.1 hg.1, add_nonneg hf.2 hg.2⟩
  | scale ha _ h => exact ⟨.scale ha h.1,mul_nonneg ha h.2⟩
  | shift x _ h => exact ⟨.shift x h.1,h.2⟩
  | step _ _ h => exact ⟨h.1.forget _ _,mul_nonneg h.2 hz⟩

/-- Extract k fair bits simultaneously, certifying the residual as a
    positive measure with bounded mass. -/
theorem Weighted.extract (h : Weighted I z F C) (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    ∃ G H : TestLaw, F = G + H ∧ Mixture I k G ∧ Mixture I 0 H ∧ H 1 * z^k ≤ C := by
  induction h generalizing k with
  | zero => exact ⟨0,0,by simp,.zero _,.zero _,by simp⟩
  | point x =>
    cases k with
    | zero => exact ⟨atom x,0,by simp,.point _,.zero _,by simp⟩
    | succ k =>
      exact ⟨0,atom x,by simp,.zero _,.point _,by simpa [atom] using
        (pow_le_one₀ hz hz' (n := k+1))⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨G,H,rfl,hG,hH,he⟩ := h₁ k
    obtain ⟨G',H',rfl,hG',hH',he'⟩ := h₂ k
    refine ⟨G+G',H+H',by abel,.add hG hG',.add hH hH',?_⟩
    rw [Pi.add_apply,add_mul]
    exact add_le_add he he'
  | scale ha _ ih =>
    obtain ⟨G,H,rfl,hG,hH,he⟩ := ih k
    refine ⟨_,_,smul_add _ G H,.scale ha hG,.scale ha hH,?_⟩
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left he ha
  | shift x _ ih =>
    obtain ⟨G,H,rfl,hG,hH,he⟩ := ih k
    exact ⟨_,_,translate_add x G H,.shift x hG,.shift x hH,he⟩
  | @step F C x y hxy h ih =>
    cases k with
    | zero =>
      have hh := (h.step hxy).basic hz
      exact ⟨_,0,(add_zero _).symm,hh.1,.zero _,by simpa using hh.2⟩
    | succ k =>
      obtain ⟨G,H,rfl,hG,hH,he⟩ := ih k
      refine ⟨_,_,fair_add x y G H,.step hxy hG,hH.forget _ _,?_⟩
      rw [show fair x y H 1 = H 1 by change (H 1 + H 1) / 2 = H 1; ring, pow_succ,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he hz

end
end Astra.Information
#print axioms Astra.Information.Weighted.extract
