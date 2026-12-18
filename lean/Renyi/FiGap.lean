import Renyi.FiSigned

/-! # The weak separation alternative for signed ratios -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

open Spacing (Apart Gap)
open Oriented (Diff diff_abs)

lemma abs_gap (A : Alphabet α) (l : ℝ) (n : ℕ) (x y : Word α n) :
    ∃ u v, val A n |l| u - val A n |l| v = val A n l x - val A n l y := by
  obtain ⟨⟨u,v⟩,h⟩ := (diff_abs (l := l) (A := A) (n := n)
    (t := val A n l x - val A n l y)).mpr ⟨(x,y),rfl⟩
  exact ⟨u,v,h⟩

lemma signed_apart (hl : |l| = β⁻¹) {x y : Word α m} (h : Apart A β⁻¹ x y) :
    ∃ u v, val A m l u - val A m l v = val A m β⁻¹ x - val A m β⁻¹ y ∧ Apart A l u v := by
  obtain ⟨⟨u,v⟩,h₀⟩ := (diff_abs (l := l) (A := A) (n := m)
    (t := val A m β⁻¹ x - val A m β⁻¹ y)).mp (by rw [hl]; exact ⟨(x,y),rfl⟩)
  change val A m l u - val A m l v = val A m β⁻¹ x - val A m β⁻¹ y at h₀
  refine ⟨u,v,h₀,?_⟩
  intro n a b he
  obtain ⟨i,j,hij⟩ := abs_gap A l n a b
  have heq : |val A m β⁻¹ x - val A m β⁻¹ y| =
      |β⁻¹^m * (val A n β⁻¹ i - val A n β⁻¹ j)| := by
    rw [hl] at hij
    rw [hij,← h₀,show val A m l u - val A m l v = -(l^m*(val A n l a - val A n l b))
      by linarith only [he],abs_neg,abs_mul,← hl,← abs_pow,abs_mul,abs_abs]
  rcases abs_eq_abs.mp heq with e|e
  · exact h n j i (by linarith only [e])
  · exact h n i j (by linarith only [e])

lemma signed_close (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hg : ∀ ρ, 0 < ρ → ¬ Gap A β ρ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ x y : Word α m,
      |(val A m l x-val A m l y)/l^m| < δ ∧ Apart A l x y := by
  obtain ⟨m,hm,i,j,he,h⟩ := Spacing.close_apart hg hb ha hp hs hd
  obtain ⟨x,y,he',h'⟩ := signed_apart hl h
  refine ⟨m,hm,x,y,?_,h'⟩
  rw [he',abs_div,abs_pow,hl,inv_pow,div_inv_eq_mul,mul_comm]
  rwa [abs_mul,abs_of_pos (by positivity : 0 < β^m)] at he

end
end Astra.Fibres
