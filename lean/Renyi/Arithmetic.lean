import Renyi.RealDigits
import Renyi.Strict
import Many.Classification

/-!
# Entropy certificates and density obstructions for algebraic contractions
The digit set is arbitrary. The same constants work at all orders.
-/

open Real NumberField IntermediateField Finset Polynomial MeasureTheory
open scoped Classical
namespace Astra.Renyi
open Many Many.Gaps
noncomputable section

def OffCircle (l : ℝ) : Prop := ∀ z : ℂ, aeval z (minpoly ℚ l) = 0 → ‖z‖ ≠ 1

theorem rational_offCircle {l : ℝ} (hl : 0 < l) (hu : l < 1)
    (hr : ∃ r : ℚ, (r:ℝ) = l) : OffCircle l := by
  obtain ⟨r,rfl⟩ := hr
  intro z hz
  change aeval z (minpoly ℚ (algebraMap ℚ ℝ r)) = 0 at hz
  rw [minpoly.eq_X_sub_C,map_sub,aeval_X,aeval_C,sub_eq_zero] at hz
  have he : z = ((r:ℝ):ℂ) := by simpa using hz
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  exact hu.ne

theorem units_zero (L : IntermediateField ℚ ℝ) [NumberField L] (x : L)
    (ho : OffCircle x) : unitCount x = 0 := by
  apply sum_eq_zero
  intro w _
  refine ite_eq_right ?_
  rw [← InfinitePlace.norm_embedding_eq]
  refine ho _ ?_
  change aeval (w.embedding.toRatAlgHom x) (minpoly ℚ (L.val x)) = 0
  rw [minpoly.algHom_eq _ L.val.injective,aeval_algHom_apply,minpoly.aeval,map_zero]

variable {α : Type} [Fintype α] (A : Alphabet α) {l q : ℝ}

theorem uniform_real (hl : 0 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (ho : OffCircle l) : ∃ C : ℝ, 0 < C ∧ UniformLists A l C := by
  let K := ℚ⟮l⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional ha.isIntegral
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let y : K := ⟨l,mem_adjoin_simple_self ℚ l⟩
  obtain ⟨C,hC,hlist⟩ := real_lists_field A K y hl hu
  rw [units_zero K y ho,zero_mul,Nat.cast_zero] at hlist
  refine ⟨C,hC,?_⟩
  simpa only [PolyLists,UniformLists,rpow_zero,mul_one] using hlist

lemma shannon_bounds (hl : 0 < l) {C s : ℝ}
    (hC : 0 < C) (hk : PolyLists A l C s) {m : ℕ} (hm : 0 < m) :
    entropy A l m - (log C + s * log m) ≤ m * rate A l ∧
    m * rate A l ≤ entropy A l m := by
  refine ⟨?_,rate_le ..⟩
  have h' := list_bound A hl hm (by positivity) (hk m hm)
  rw [log_mul hC.ne' (by positivity),log_rpow (by positivity)] at h'
  exact h'

theorem real_bounds (hl : 0 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l) :
    ∃ (E : ℝ) (s : ℕ), ∀ m : ℕ, 0 < m →
      (entropy A l m - (E + s * log m) ≤ m * rate A l ∧
        m * rate A l ≤ entropy A l m) ∧
      ∀ q : ℝ, 1 < q → H A l q m - (E + s * log m) ≤ m * h A l q ∧
        m * h A l q ≤ H A l q m := by
  obtain ⟨C,s,hC,hk⟩ := real_lists A hl hu ha
  exact ⟨log C,s,fun _ hm => ⟨shannon_bounds A hl hC hk hm,
    fun _ hq => poly_bounds A hl hq hC hk hm⟩⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem real_strict {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hp : ¬ IsPisot a) (hs : ¬ IsSalem a)
    (ho : OffCircle a⁻¹) (hq : 1 < q) (hf : HasDensityIn (law A a⁻¹) q) :
    log a < h A a⁻¹ q := by
  have hl : 0 < a⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ ha
  obtain ⟨C,hC,hk⟩ := uniform_real A hl hu halg.inv ho
  have hg := Many.strict A ha ha' halg hp hs hf.1
  simpa only [inv_inv] using strict A hl hu hq hC hk (by simpa only [inv_inv] using hg) hf

theorem real_log_strict {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hp : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    ∃ s : ℕ, ∀ q : ℝ, 1 < q → HasDensityIn (law A a⁻¹) q →
      LogMoment (law A a⁻¹) q (s*(q-1)) → log a < h A a⁻¹ q := by
  have hl : 0 < a⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ ha
  obtain ⟨C,s,hC,hk⟩ := real_lists A hl hu halg.inv
  refine ⟨s,fun q hq hf hi => ?_⟩
  have hg := Many.strict A ha ha' halg hp hs hf.1
  simpa only [inv_inv] using strict_log A hl hu hq hC (by positivity) hk
    (by simpa only [inv_inv] using hg) hf hi

end
end Astra.Renyi
#print axioms Astra.Renyi.real_strict
#print axioms Astra.Renyi.real_log_strict
#print axioms Astra.Renyi.real_bounds
