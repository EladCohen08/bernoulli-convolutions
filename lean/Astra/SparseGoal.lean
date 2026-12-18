import Astra.Fourier.FiniteHeight

/-! # Interfaces for the sparse-polynomial proof
The number m of occupied cells is fixed before the cell size tends
to infinity. The starting offset may be a small multiple of 1/(m+1).
-/
noncomputable section
open Polynomial NumberField Real MeasureTheory
namespace Astra.Fourier
variable {K : Type*} [Field K] [NumberField K]

def SparseCore (α : K) (w : InfinitePlace K) (κ : ℝ) (d0 : ℕ) : Prop :=
  ∃ ρ > (0:ℝ), ∀ m : ℕ, ∃ δ > (0:ℝ), ∀ (cd : CoreData K) (I : IntData cd),
    cd.α = α → cd.w0 = w → cd.d0 = d0 →
    cd.Λ ≤ κ * (cd.D + 1) → log I.Hg ≤ κ * (cd.D + 1) →
    log I.Hd ≤ κ * (cd.D + 1) → 1 ≤ cd.w0 (cd.f.eval cd.x - cd.y) →
    ((cd.n + cd.D + 1 : ℕ) : ℝ) ≤ δ * cd.G →
    (cd.J : ℝ) ≤ ρ / (m+1) * (cd.n * cd.G) →
    cd.f.support.card ≤ m → False

def ManyDeviations (a : ℝ) (F : ℤ[X]) : Prop :=
  ∀ A > (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Set.Icc (1:ℝ) a,
    A * log N ≤ ((devSet a ξ (1 / coeffSum F) N).card : ℝ)

def SparseCurve (K : Type*) [Field K] : Prop :=
  ∀ b : ℕ, ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (R : BiPoly K) (f : K[X]) (n e : ℕ),
    Irreducible R → 2 ≤ R.natDegree → R.natDegree ≤ b →
    (∀ i, (R.coeff i).natDegree ≤ e) → X^n ∣ R.eval f →
    n ≤ C₀ * (f.support.card + 1) * e

end Astra.Fourier
