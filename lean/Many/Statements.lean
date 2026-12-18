import Many.Affine

/-! # Public finite-alphabet results
The law is an infinite product with arbitrary positive weights. The
tests use the entropy of exact values, computed before normalization.
Only the forward implication from entropy to a density uses the
arithmetic restriction on the digit positions. -/
open MeasureTheory Filter Topology Real
namespace Astra.Many
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)

include hw hne

theorem entropy_limit_general (lam : ℝ) :
    Tendsto (fun n : ℕ => blockEntropy μ d lam n / n) atTop (𝓝 (entropyRate μ d lam)) := by
  obtain ⟨C⟩ := normalize μ d hw hne
  simp only [C.entropy_eq,C.rate_eq]
  exact entropy_limit C.A lam

theorem pure {lam : ℝ} (hl : 0 < lam) (hu : lam < 1)
    (hna : ¬ distribution μ d lam ≪ volume) :
    Measure.MutuallySingular (distribution μ d lam) volume := by
  obtain ⟨C⟩ := normalize μ d hw hne
  rw [C.law_eq hl hu,affine_iff C.pos] at hna
  rw [C.law_eq hl hu]
  exact singular_affine C.pos _ (singular_of_not_ac C.A hl hu hna)

variable {a : ℝ} (ha : 1 < a) (ha' : a < 2) (halg : IsAlgebraic ℚ a)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a)

include ha ha' halg hi hs

/-- Strict necessity applies to arbitrary real digit positions. -/
theorem real_strict (hac : distribution μ d a⁻¹ ≪ volume) :
    log a < entropyRate μ d a⁻¹ := by
  obtain ⟨C⟩ := normalize μ d hw hne
  rw [C.law_eq (by positivity) (inv_lt_one_of_one_lt₀ ha),affine_iff C.pos] at hac
  rw [C.rate_eq]
  exact strict C.A ha ha' halg hi hs hac

theorem real_singular (h : entropyRate μ d a⁻¹ ≤ log a) :
    Measure.MutuallySingular (distribution μ d a⁻¹) volume :=
  pure μ d hw hne (by positivity) (inv_lt_one_of_one_lt₀ ha)
    (fun hac => h.not_gt (real_strict μ d hw hne ha ha' halg hi hs hac))

/-- It suffices to have algebraic ratios of digit differences. -/
theorem ratio_classification
    (hd : ∀ i j k, d k ≠ d j → IsAlgebraic ℚ ((d i-d j)/(d k-d j))) :
    (distribution μ d a⁻¹ ≪ volume ↔ log a < entropyRate μ d a⁻¹) ∧
    (Measure.MutuallySingular (distribution μ d a⁻¹) volume ↔ entropyRate μ d a⁻¹ ≤ log a) := by
  obtain ⟨C⟩ := normalize μ d hw hne
  have had (i) : IsAlgebraic ℚ (C.A.d i) := by
    rw [C.normalized]
    refine hd _ _ _ ?_
    rw [C.digits,C.digits,C.A.one,C.A.zero]
    linarith [C.pos]
  have hiff : distribution μ d a⁻¹ ≪ volume ↔ log a < entropyRate μ d a⁻¹ := by
    rw [C.law_eq (by positivity) (inv_lt_one_of_one_lt₀ ha),affine_iff C.pos,C.rate_eq]
    exact criterion C.A ha ha' halg hi hs had
  refine ⟨hiff,?_,real_singular μ d hw hne ha ha' halg hi hs⟩
  rintro ⟨S,hm,h0,hc⟩
  by_contra! hgt
  have h1 := hiff.mpr hgt hc
  rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
  exact one_ne_zero h1

/-- The finite algebraic digit classification. -/
theorem classification (hd : ∀ i, IsAlgebraic ℚ (d i)) :
    (distribution μ d a⁻¹ ≪ volume ↔ log a < entropyRate μ d a⁻¹) ∧
    (Measure.MutuallySingular (distribution μ d a⁻¹) volume ↔ entropyRate μ d a⁻¹ ≤ log a) := by
  apply ratio_classification μ d hw hne ha ha' halg hi hs
  intro i j k _
  rw [div_eq_mul_inv]
  exact ((hd i).sub (hd j)).mul ((hd k).sub (hd j)).inv

end
end Astra.Many
#print axioms Astra.Many.real_strict
#print axioms Astra.Many.real_singular
#print axioms Astra.Many.ratio_classification
#print axioms Astra.Many.classification
