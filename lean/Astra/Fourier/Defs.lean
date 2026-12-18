import Astra.Fourier.Product

/-!
# Statements: separated deviations of algebraic powers and Fourier decay

Target: `papers/ALGEBRAIC-POWERS.md`, equation (2), for every real algebraic `α > 1` whose
Mahler measure exceeds `α`, and the arithmetic estimate (1) specialised to shift `η = 0` and
separation `R = 1`.

* `AlgBase α F` : `F ∈ ℤ[X]` is irreducible (hence primitive and the minimal polynomial of `α`
  up to sign), has positive leading coefficient, `F(α) = 0`, `1 < α < M(F)`.
* `devSet α ξ δ N = {1 ≤ j ≤ N : ‖ξ α^j‖ ≥ δ}`; the paper's `𝒟` for `η = 0` is
  `devSet α ξ (1 / H_F) N` (since `‖h·0‖ = 0`).
* `ArithGeneric`, `ArithBorder` : equation (1) with `η = 0`, `R = 1` (so `T = N`), stated for
  `R = 1`-separated subsets of `𝒟` (distances strictly greater than one).
* `FourierGeneric`, `FourierBorder` : equation (2), with Mathlib's `charFun` (`∫ e^{i t x} dμ`).
  The normalisation of the frequency does not affect the statement.
-/

noncomputable section

open Polynomial MeasureTheory

namespace Astra.Fourier

/-- Distance to the nearest integer. -/
def distZ (t : ℝ) : ℝ := |t - round t|

/-- The deviation set `{1 ≤ j ≤ N : ‖ξ α^j‖ ≥ δ}`. -/
def devSet (α ξ δ : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun j => δ ≤ distZ (ξ * α ^ j))

/-- `H_F = ∑ |a_i|`. -/
def coeffSum (F : ℤ[X]) : ℝ := ∑ i ∈ F.support, |(F.coeff i : ℝ)|

/-- The Mahler measure of an integer polynomial (Mathlib's definition over `ℂ`). -/
def mahler (F : ℤ[X]) : ℝ := (F.map (Int.castRingHom ℂ)).mahlerMeasure

/-- Standing hypotheses of the paper. -/
structure AlgBase (α : ℝ) (F : ℤ[X]) : Prop where
  one_lt : 1 < α
  irred : Irreducible F
  lead_pos : 0 < F.leadingCoeff
  root : aeval α F = 0
  lt_mahler : α < mahler F

/-- A set of naturals all of whose pairwise distances exceed `R`. -/
def Separated (R : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R < Int.natAbs ((i : ℤ) - j)

/-- Equation (1), `η = 0`, `R = 1`, case `M ≠ α²`. -/
def ArithGeneric (α : ℝ) (F : ℤ[X]) : Prop :=
  ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Set.Icc (1 : ℝ) α,
    ∃ S ⊆ devSet α ξ (1 / coeffSum F) N, Separated 1 S ∧
      c * Real.log N ^ 2 ≤ S.card

/-- Equation (1), `η = 0`, `R = 1`, case `M = α²`. -/
def ArithBorder (α : ℝ) (F : ℤ[X]) : Prop :=
  ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Set.Icc (1 : ℝ) α,
    ∃ S ⊆ devSet α ξ (1 / coeffSum F) N, Separated 1 S ∧
      c * (Real.log N / Real.log (Real.log N)) ^ 2 ≤ S.card

/-- Equation (2), case `M ≠ α²`, with `U = log log |λ|`. -/
def FourierGeneric (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ Λ : ℝ, ∀ t : ℝ, Λ ≤ |t| →
    ‖charFun (bernoulliConv α) t‖ ≤ Real.exp (-c * Real.log (Real.log |t|) ^ 2)

/-- Equation (2), case `M = α²`. -/
def FourierBorder (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ Λ : ℝ, ∀ t : ℝ, Λ ≤ |t| →
    ‖charFun (bernoulliConv α) t‖ ≤
      Real.exp (-c * (Real.log (Real.log |t|) / Real.log (Real.log (Real.log |t|))) ^ 2)

/-- The exact target: equation (2) for all algebraic bases with `M > α`. -/
def Target : Prop :=
  ∀ (α : ℝ) (F : ℤ[X]), AlgBase α F →
    (mahler F ≠ α ^ 2 → FourierGeneric α) ∧ (mahler F = α ^ 2 → FourierBorder α)

/-- The arithmetic estimate (1) at `η = 0`, `R = 1` for all such bases. -/
def ArithTarget : Prop :=
  ∀ (α : ℝ) (F : ℤ[X]), AlgBase α F →
    (mahler F ≠ α ^ 2 → ArithGeneric α F) ∧ (mahler F = α ^ 2 → ArithBorder α F)

end Astra.Fourier
