import Many.Pack

/-! # The product measure and its prefix marginal -/
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal Classical
namespace Astra.Many
open Information
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)
variable [MeasurableSpace α] [MeasurableSingletonClass α]

def pmf : PMF α := PMF.ofFintype (fun i => ENNReal.ofReal (A.p i)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (A.pos i).le),A.total,ENNReal.ofReal_one])

def letterLaw := (pmf A).toMeasure
instance : IsProbabilityMeasure (letterLaw A) := by unfold letterLaw; infer_instance
def seqLaw : Measure (ℕ → α) := Measure.infinitePi (fun _ => letterLaw A)
instance : IsProbabilityMeasure (seqLaw A) := by unfold seqLaw; infer_instance

def series (lam : ℝ) (ω : ℕ → α) := ∑' i, lam^i * A.d (ω i)
def law (lam : ℝ) := (seqLaw A).map (series A lam)
instance (lam : ℝ) : IsProbabilityMeasure (law A lam) := by unfold law; infer_instance

variable {lam : ℝ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma summable_term (h0 : 0 ≤ lam) (h1 : lam < 1) (ω : ℕ → α) :
    Summable (fun i => lam ^ i * A.d (ω i)) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg h0 i) (A.lo _))
    (fun i => by simpa using mul_le_mul_of_nonneg_left (A.hi (ω i)) (pow_nonneg h0 i))
    (summable_geometric_of_lt_one h0 h1)

lemma measurable_term (lam : ℝ) (k : ℕ) : Measurable (fun ω : ℕ → α => lam ^ k * A.d (ω k)) :=
  (measurable_of_countable (fun b : α => lam ^ k * A.d b)).comp (measurable_pi_apply k)

lemma measurable_series (lam : ℝ) : Measurable (series A lam) :=
  Measurable.tsum (fun i => measurable_term A lam i)

def partialSum (lam : ℝ) (n : ℕ) (ω : ℕ → α) := ∑ i ∈ range n, lam^i * A.d (ω i)
def first (n : ℕ) (ω : ℕ → α) (i : Fin n) := ω i
omit [Fintype α] [MeasurableSingletonClass α] in
lemma measurable_first (n : ℕ) : Measurable (first (α := α) n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

lemma single (x : α) : letterLaw A {x} = ENNReal.ofReal (A.p x) :=
  PMF.toMeasure_apply_singleton _ x (measurableSet_singleton _)

lemma first_wt (n : ℕ) (x : Word α n) :
    ((seqLaw A).map (first n)).real {x} = (letters A n).wt x := by
  let ω : ℕ → α := fun i => if h : i < n then x ⟨i,h⟩ else A.left
  have he : first n ⁻¹' {x} = Set.pi (range n : Set ℕ) (fun i => {ω i}) := by
    ext y
    change first n y = x ↔ ∀ i ∈ (range n : Set ℕ), y i ∈ ({ω i} : Set α)
    constructor
    · intro h i hi
      have hi' : i < n := mem_range.mp hi
      simpa [ω,hi',first] using congrFun h ⟨i,hi'⟩
    · intro h
      funext i
      simpa [ω,first] using h i (mem_range.mpr i.isLt)
  rw [measureReal_def, Measure.map_apply (measurable_first _) (measurableSet_singleton _),
    he,seqLaw,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [single]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (A.pos _).le), ENNReal.toReal_ofReal
    (prod_nonneg fun i _ => (A.pos _).le),← Fin.prod_univ_eq_prod_range]
  simp [letters,Tensor.Law.wt,ω]

theorem prefix_expectation (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (∫ ω, f (partialSum A lam n ω) ∂seqLaw A) = prefixTest A lam n f := by
  let g := fun x => f (val A n lam x)
  have he (ω) : f (partialSum A lam n ω) = g (first n ω) := by
    unfold partialSum
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [he]
  rw [← integral_map (measurable_first n).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [first_wt A,smul_eq_mul]
  rfl

theorem prefix_integral (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂(seqLaw A).map (partialSum A lam n)) =
      prefixTest A lam n f := by
  have h : Measurable (partialSum A lam n) :=
    Finset.measurable_sum _ (fun i _ => measurable_term A lam i)
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable]
  exact prefix_expectation A lam n f

end
end Astra.Many
#print axioms Astra.Many.prefix_integral
