import Astra.SparseGoal

open Polynomial NumberField Real
namespace Astra.Fourier
variable {K : Type*} [Field K] [NumberField K]

/-- Uniform small-height lifting for bounded degree. -/
def LiftGoal (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ t : ℕ, ∃ C₀ > (0:ℝ), ∀ (cd : CoreData K) (R : BiPoly K) (H : ℝ),
    R.natDegree ≤ t → (∀ j, (R.coeff j).natDegree ≤ cd.n) →
    (∀ j, HtLe (R.coeff j) H) → HtLe cd.f H → ev2 R cd.x cd.y = 0 →
    C₀ * (H + cd.n + 1 + cd.Λ + cd.d0 * logM cd.α) <
      cd.G * (logM cd.α - log (cd.w0 cd.α)) → X^cd.n ∣ R.eval cd.f

/-- Algebraic extraction, before the lifting step. -/
def FactorGoal (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ t : ℕ, ∃ C₀ > (0:ℝ), ∀ (P Q : BiPoly K) (n e : ℕ) (H : ℝ) (x y : K),
    P ≠ 0 → Q ≠ 0 → P.natDegree ≤ t → Q.natDegree ≤ t →
    (∀ j, (P.coeff j).natDegree ≤ n) → (∀ j, (Q.coeff j).natDegree ≤ e) → e ≤ n →
    (∀ j, HtLe (P.coeff j) H) → (∀ j, HtLe (Q.coeff j) H) →
    ev2 P x y = 0 → ev2 Q x y = 0 → C₀ * (H + n + 1) < Height.logHeight₁ x →
    ∃ R : BiPoly K, Irreducible R ∧ 1 ≤ R.natDegree ∧ R.natDegree ≤ P.natDegree ∧
      (∀ j, (R.coeff j).natDegree ≤ e) ∧ (∀ j, HtLe (R.coeff j) (C₀ * (H+n+1))) ∧
      ev2 R x y = 0
end Astra.Fourier
