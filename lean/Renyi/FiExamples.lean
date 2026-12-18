import Renyi.FiGoldenCount

/-! # The collision-free parameter three halves and the signed pressure theorem -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

/-- The first digit has value 2/3 in this example.
The interval is [0,2], and the rate is per digit, with natural logarithms. -/
theorem three_halves :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 2),
      Tendsto (fun n : ℕ => log ((betaWords (3/2) n x).card : ℝ)/n) atTop
        (𝓝 (log (4/3))) := by
  obtain ⟨ha,hd⟩ := Regularity.power_arithmetic (by norm_num : 0 < ((3/2:ℝ)⁻¹))
    (by norm_num) (n := 1) Nat.one_pos (r := 2/3) (by norm_num)
  have he := beta_distinct (by norm_num : 1 < (3/2:ℝ)) (by norm_num)
    (by simpa only [inv_inv] using ha.inv) hd
  rwa [show 1/((3/2:ℝ)-1) = 2 by norm_num,show 2/((3/2:ℝ)) = 4/3 by norm_num] at he

/-- No entropy hypothesis in the whole binary range. The digits form
an arbitrary normalized finite alphabet, with label weights positive. -/
theorem signed_pressures (A : Alphabet α) (hl : |l| = β⁻¹)
    (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    0 < volume (law A l).support ∧
    ∀ᵐ x ∂volume.restrict (law A l).support,
      (∀ q : ℝ, 0 ≤ q → Tendsto (exponent A l q x) atTop (𝓝 (growth A l (log β) q))) ∧
      (∀ q : ℝ, Tendsto (wordExponent A l q x) atTop (𝓝 (wordGrowth A l (log β) q))) :=
  pressures A hl hb ha hp hs (signed_surplus A hl hb hu ha hp hs)

#print axioms signed_pressures
#print axioms three_halves

end
end Astra.Fibres
