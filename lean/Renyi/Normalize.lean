import Renyi.Statement
import Renyi.OInfinity

/-! # Translating the main theorem to arbitrary finite real alphabets -/
open Real MeasureTheory Filter Topology Finset
open scoped Classical
namespace Astra.RandomSeries
open Many (Coordinates)
noncomputable section

variable {α : Type} [MeasurableSpace α] [Fintype α]
    {p : Measure α} {d : α → ℝ} (C : Coordinates p d) (l : ℝ) {q : ℝ}

lemma atom_eq {n : ℕ} (w : Fin n → α) :
    atom p d l w = Renyi.weight C.A l n (Many.val C.A n l w) := by
  have he (v : Fin n → α) :
      value d l v = (∑ j : Fin n, l^j.val*C.c) + C.b*Many.val C.A n l v := by
    unfold value Many.val Many.term
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [C.digits]; ring
  simp only [atom,he,add_right_inj,mul_right_inj' C.pos.ne',
    Renyi.weight,Renyi.fiberMass,weight,Tensor.Law.wt,Many.letters,C.weights]

lemma block_eq (hq : 1 < q) (n : ℕ) :
    blockEntropy p d l q n = Renyi.H C.A l q n := by
  have he : Renyi.Z C.A l q n =
      ∑ w : Fin n → α, weight p w * atom p d l w ^ (q-1) := by
    calc
      _ = ∑ x ∈ Renyi.atoms C.A l n, Renyi.weight C.A l n x *
          Renyi.weight C.A l n x ^ (q-1) :=
        sum_congr rfl fun x h => Orders.power_step (Renyi.weight_pos _ _ h).le hq
      _ = _ := by
        rw [Renyi.grouped C.A l n (fun x => Renyi.weight C.A l n x ^ (q-1))]
        simp only [atom_eq C,weight,Tensor.Law.wt,Many.letters,C.weights]
  rw [blockEntropy,Renyi.H,he]

lemma rate_eq (hq : 1 < q) : rate p d l q = Renyi.h C.A l q := by
  simp only [rate,Renyi.h,block_eq C l hq]

lemma max_eq (n : ℕ) : largestAtom p d l n = Orders.topAtom C.A l n := by
  obtain ⟨x,hx,he⟩ := Orders.topAtom_mem C.A l n
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  have : Nonempty (Fin n → α) := ⟨w⟩
  apply le_antisymm
  · refine ciSup_le (fun v => ?_)
    rw [atom_eq C]
    exact le_sup' _ (mem_image_of_mem _ (mem_univ v))
  rw [← he,← atom_eq C]
  exact le_ciSup (Set.finite_range _).bddAbove w

lemma minRate_eq : minRate p d l = Orders.hTop C.A l := by
  simp only [minRate,Orders.hTop,max_eq C]

variable [IsProbabilityMeasure p] [MeasurableSingletonClass α]

lemma distribution_eq (hu : |l| < 1) :
    distribution p d l = (Many.law C.A l).map (fun x => C.c / (1-l) + C.b*x) := by
  unfold Many.law distribution
  rw [Measure.map_map (by fun_prop) (Many.measurable_series C.A l)]
  unfold Many.seqLaw
  rw [C.letter]
  congr 1
  funext ω
  have h1 := (hasSum_geometric_of_norm_lt_one (show ‖l‖ < 1 by rwa [Real.norm_eq_abs])).mul_left C.c
  have h2 := (Square.signed_sum C.A hu ω).hasSum.mul_left C.b
  have h := h1.add h2
  simp only [Function.comp_apply,Many.series,div_eq_mul_inv]
  refine HasSum.tsum_eq ?_
  convert h using 1
  funext i
  rw [C.digits]
  ring

variable {l}

include C in
theorem formula_of_coordinates (hl : l ≠ 0) (hu : |l| < 1) (hq : 1 < q) :
    DimensionFormula p d l q := by
  unfold DimensionFormula
  simp only [block_eq C l hq,rate_eq C l hq,distribution_eq C l hu]
  exact ⟨Renyi.h_limit C.A _ hq,(Orders.dimension_iff _ hq).mp
    (Orders.affine_dimension _ C.pos hq (Orders.signed_dimension C.A hl hu hq))⟩

include C in
theorem max_of_coordinates (hl : l ≠ 0) (hu : |l| < 1) : MaxDimensionFormula p d l := by
  unfold MaxDimensionFormula
  simp only [max_eq C,minRate_eq C]
  refine ⟨Orders.topAtom_limit C.A _,?_⟩
  have : IsProbabilityMeasure (distribution p d l) := by unfold distribution; infer_instance
  refine Orders.frostman_of_orders _
    (tendsto_const_nhds.min ((Orders.h_limit_infty C.A l).div_const _)) (fun q hq => ?_)
  rw [distribution_eq C l hu]
  exact Orders.affine_dimension _ C.pos hq (Orders.signed_dimension C.A hl hu hq)

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.formula_of_coordinates
#print axioms Astra.RandomSeries.max_of_coordinates
