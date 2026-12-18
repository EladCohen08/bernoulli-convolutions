import Renyi.SqSign

/-! # Splitting a complex random series into independent residue classes -/
open MeasureTheory Complex
open scoped ENNReal
namespace Astra.Planar
open Many (Alphabet seqLaw letterLaw)
noncomputable section

def scatter {α : Type} (m : ℕ) (ω : ℕ → α) (i : Fin m) (k : ℕ) :=
  ω (m*k+i.val)

variable {α : Type} [Fintype α] (A : Alphabet α)

def series (z : ℂ) (ω : ℕ → α) := ∑' i, z^i * (A.d (ω i) : ℂ)

lemma split_series {ρ : ℝ} (hu : ρ^2 < 1) (ω : ℕ → α) :
    series A (ρ*I) ω =
      (Many.series A (-(ρ^2)) (scatter 2 ω 0) : ℂ) +
        (ρ*I) * Many.series A (-(ρ^2)) (scatter 2 ω 1) := by
  have he : ((ρ:ℂ)*I)^2 = (↑(-(ρ^2)) : ℂ) := by
    rw [mul_pow,I_sq,ofReal_neg,ofReal_pow,mul_neg_one]
  have hl : |-(ρ^2)| < 1 := by rwa [abs_neg,abs_of_nonneg (sq_nonneg _)]
  have ht (j : Fin 2) : HasSum (fun k : ℕ =>
      ((ρ:ℂ)*I)^(2*k) * A.d (scatter 2 ω j k))
      (↑(Many.series A (-(ρ^2)) (scatter 2 ω j)) : ℂ) := by
    simpa only [Many.series,pow_mul,he,ofReal_mul,ofReal_pow] using
      (Complex.hasSum_ofReal.mpr (Square.signed_sum A hl (scatter 2 ω j)).hasSum)
  refine HasSum.tsum_eq (HasSum.even_add_odd (f := fun i => ((ρ:ℂ)*I)^i*A.d (ω i)) (ht 0) ?_)
  refine ((ht 1).mul_left (ρ*I)).congr_fun fun i => ?_
  symm
  change (ρ:ℂ)*I*(((ρ:ℂ)*I)^(2*i) * A.d (ω (2*i+1))) =
    ((ρ:ℂ)*I)^(2*i+1)*A.d (ω (2*i+1))
  rw [pow_succ]
  ring

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSingletonClass α] in
lemma measurable_scatter (m : ℕ) : Measurable (scatter (α := α) m) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply (m*k+i.val)

omit [MeasurableSingletonClass α] in
lemma scatter_law (m : ℕ) :
    (seqLaw A).map (scatter m) = Measure.infinitePi (fun _ : Fin m => seqLaw A) := by
  let f := fun p : Fin m × ℕ => m*p.2 + p.1.val
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change m*x+i.val = m*y+j.val at he
    have hh (a b : ℕ) (t : Fin m) (hab : a < b) : m*a+t.val < m*b := by
      calc m*a+t.val < m*(a+1) := by rw [mul_add,mul_one]; exact Nat.add_lt_add_left t.isLt _
           _ ≤ _ := Nat.mul_le_mul_left _ hab
    have hxy : x = y := by
      rcases lt_trichotomy x y with h|h|h
      · have := hh _ _ i h; omega
      · exact h
      have := hh _ _ j h; omega
    subst y
    exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) rfl
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => letterLaw A) hf
  have hh := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : ℕ) => letterLaw A)
  rw [← h,Measure.map_map (MeasurableEquiv.curry _ _ _).measurable (by fun_prop)] at hh
  exact hh

def halves (ω : ℕ → α) := (scatter 2 ω 0,scatter 2 ω 1)

omit [MeasurableSingletonClass α] in
theorem halves_law : (seqLaw A).map halves = (seqLaw A).prod (seqLaw A) := by
  have hh := Measure.infinitePi_map_eval_prod (P := fun _ : Fin 2 => seqLaw A)
    (by decide : (0:Fin 2) ≠ 1)
  rw [← scatter_law,Measure.map_map (by fun_prop) (measurable_scatter _)] at hh
  exact hh

lemma measurable_series (z : ℂ) : Measurable (series A z) :=
  Measurable.tsum fun i =>
    (measurable_of_countable (fun a => z^i * (A.d a : ℂ))).comp (measurable_pi_apply i)

def law (z : ℂ) := (seqLaw A).map (series A z)

instance (z : ℂ) : IsProbabilityMeasure (law A z) := by unfold law; infer_instance

def plane (ρ : ℝ) (x : ℝ × ℝ) := (x.1:ℂ) + ρ * I * x.2

theorem imaginary_law {ρ : ℝ} (hu : ρ^2 < 1) :
    law A (ρ*I) =
      ((Many.law A (-(ρ^2))).prod (Many.law A (-(ρ^2)))).map (plane ρ) := by
  have hm := Many.measurable_series A (-(ρ^2))
  have hi : Measurable (plane ρ) := by unfold plane; fun_prop
  have hh : Measurable (halves (α := α)) :=
    ((measurable_pi_apply 0).comp (measurable_scatter 2)).prodMk
      ((measurable_pi_apply 1).comp (measurable_scatter 2))
  rw [Many.law,Measure.map_prod_map _ _ hm hm,← halves_law,Measure.map_map
    (hm.prodMap hm) hh,Measure.map_map hi ((hm.prodMap hm).comp hh)]
  exact congrArg (Measure.map · (seqLaw A)) (funext (split_series A hu))

end
end Astra.Planar
#print axioms Astra.Planar.imaginary_law
