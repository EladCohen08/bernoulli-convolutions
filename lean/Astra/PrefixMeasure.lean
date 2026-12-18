import Astra.IndependentPairs
import Astra.Density.Fourier

/-! # The finite mixture represents the prefix of the same infinite process

Cylinder probabilities identify the distribution of the first n
letters. All real tests work on the finite domain, even unbounded ones.
-/
open MeasureTheory Finset
namespace Astra.Information
noncomputable section

def firstBits (n : ℕ) (ω : ℕ → Bool) (i : Fin n) := ω i

theorem measurable_firstBits (n : ℕ) : Measurable (firstBits n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1)

theorem firstBits_wt (n : ℕ) (x : Fin n → Bool) :
    ((Density.bitsMeasure p).map (firstBits n)).real {x} = (coin n p hp hp').wt x := by
  let ω : ℕ → Bool := fun i => if h : i < n then x ⟨i,h⟩ else false
  have he : firstBits n ⁻¹' {x} = Density.cyl ω n := by
    ext y
    change firstBits n y = x ↔ ∀ i ∈ (range n : Set ℕ), y i ∈ ({ω i} : Set Bool)
    constructor
    · intro h i hi
      have hi' : i < n := mem_range.mp hi
      simpa [ω,hi',firstBits] using congrFun h ⟨i,hi'⟩
    · intro h
      ext i
      simpa [ω,firstBits] using h i (mem_range.mpr i.isLt)
  rw [measureReal_def, Measure.map_apply (measurable_firstBits _) (measurableSet_singleton _),
    he,Density.bitsMeasure_cyl hp.le hp'.le, ENNReal.toReal_ofReal
      (prod_nonneg fun i _ => (Density.wt_pos hp hp' (ω i)).le),
    ← Fin.prod_univ_eq_prod_range]
  simp [coin,Tensor.Law.wt,ω,Density.wt]

theorem prefix_expectation (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (∫ ω, f (Density.partSum lam n ω) ∂Density.bitsMeasure p) = prefixLaw hp hp' lam n f := by
  let g := fun x => f (value n lam x)
  have he (ω) : f (Density.partSum lam n ω) = g (firstBits n ω) := by
    unfold Density.partSum
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [he]
  rw [← integral_map (measurable_firstBits n).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [firstBits_wt hp hp',smul_eq_mul]
  rfl

theorem prefix_integral (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂(Density.bitsMeasure p).map (Density.partSum lam n)) =
      prefixLaw hp hp' lam n f := by
  have h : Measurable (Density.partSum lam n) :=
    Finset.measurable_sum _ (fun i _ => Density.measurable_term lam i)
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable]
  exact prefix_expectation hp hp' lam n f

end
end Astra.Information
#print axioms Astra.Information.prefix_integral
