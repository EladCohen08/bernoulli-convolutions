import Renyi.ODimension
import Many.Affine

/-! # Blocking a signed digit expansion into independent normalized letters -/
open MeasureTheory Filter Topology Finset Real
open scoped ENNReal Classical
namespace Astra.Orders
open Many (Alphabet Word val letters letterLaw seqLaw law partialSum Coordinates)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {m : ℕ} {l : ℝ}

def chunks (m : ℕ) (ω : ℕ → α) (k : ℕ) (i : Fin m) := ω (m*k+i.val)

omit [Fintype α] [MeasurableSingletonClass α] in
lemma measurable_chunks (m : ℕ) : Measurable (chunks (α := α) m) :=
  Measurable.of_eval fun k => Measurable.of_eval fun i => measurable_pi_apply (m*k+i.val)

def bundle (m : ℕ) := Measure.infinitePi (fun _ : Fin m => letterLaw A)

instance (m : ℕ) : IsProbabilityMeasure (bundle A m) := by unfold bundle; infer_instance

lemma bundle_weight (m : ℕ) (x : Word α m) : (bundle A m).real {x} = (letters A m).wt x := by
  rw [measureReal_def,bundle,Measure.infinitePi_eq_pi,Measure.pi_singleton]
  simp only [Many.single,← ENNReal.ofReal_prod_of_nonneg (fun i _ => (A.pos (x i)).le),
    ENNReal.toReal_ofReal (prod_nonneg fun i _ => (A.pos (x i)).le)]
  rfl

omit [MeasurableSingletonClass α] in
lemma chunks_law (m : ℕ) :
    (seqLaw A).map (chunks m) = Measure.infinitePi (fun _ : ℕ => bundle A m) := by
  let f := fun p : ℕ × Fin m => m*p.1 + p.2.val
  have hf : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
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
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => letterLaw A) hf
  have hh := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) => letterLaw A)
  rw [← h,Measure.map_map (MeasurableEquiv.curry _ _ _).measurable (by fun_prop)] at hh
  exact hh

abbrev Grouping (l : ℝ) (m : ℕ) := Coordinates (bundle A m) (val A m l)

theorem grouping (l : ℝ) (hm : 0 < m) : Nonempty (Grouping A l m) := by
  apply Many.normalize
  · intro x
    rw [bundle_weight]
    exact Many.positive ..
  let i : Fin m := ⟨0,hm⟩
  let x : Word α m := fun _ => A.left
  let y : Word α m := fun j => if j = i then A.right else A.left
  refine ⟨x,y,?_⟩
  have hx : val A m l x = 0 := by simp [Many.val,Many.term,x,A.zero]
  have hy : val A m l y = 1 := by
    unfold Many.val
    rw [sum_eq_single i]
    · simp [Many.term,y,i,A.one]
    · intro j _ hj
      simp [Many.term,y,hj,A.zero]
    simp
  rw [hx,hy]
  exact zero_lt_one

variable {A} (C : Grouping A l m)

omit [MeasurableSingletonClass α] in
lemma prefix_chunk (n : ℕ) (ω : ℕ → α) :
    partialSum A l (m*n) ω =
      (∑ i ∈ range n, (l^m)^i*C.c) + C.b*partialSum C.A (l^m) n (chunks m ω) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have he : (∑ i ∈ range m, l^(m*n+i)*A.d (ω (m*n+i))) =
        (l^m)^n * val A m l (chunks m ω n) := by
      rw [← Fin.sum_univ_eq_sum_range,Many.val,mul_sum]
      simp only [pow_add,pow_mul,Many.term,chunks,mul_assoc]
    unfold partialSum at ih ⊢
    rw [Nat.mul_succ,sum_range_add,ih,he,C.digits,sum_range_succ,sum_range_succ]
    ring

lemma seq_group : (seqLaw A).map (chunks m) = seqLaw C.A := by
  rw [chunks_law,seqLaw,C.letter]

lemma grouped_law (hm : 0 < m) (hu : |l| < 1) (hp : 0 < l^m) :
    law A l = (law C.A (l^m)).map (fun x => C.c/(1-l^m)+C.b*x) := by
  have hl : l^m < 1 := (le_abs_self _).trans_lt (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hu hm.ne')
  have he (ω : ℕ → α) :
      Many.series A l ω = C.c/(1-l^m) + C.b*Many.series C.A (l^m) (chunks m ω) := by
    have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
    have hh := ((Square.signed_sum A hu ω).hasSum.tendsto_sum_nat).comp ht
    have ht' := ((hasSum_geometric_of_lt_one hp.le hl).mul_right C.c).tendsto_sum_nat.add
      ((Many.summable_term C.A hp.le hl (chunks m ω)).hasSum.tendsto_sum_nat.const_mul C.b)
    rw [mul_comm _ C.c,← div_eq_mul_inv] at ht'
    exact tendsto_nhds_unique hh (ht'.congr fun n => (prefix_chunk C n ω).symm)
  rw [Many.law,Many.law,← seq_group C,Measure.map_map (Many.measurable_series _ _)
    (measurable_chunks _),Measure.map_map (by fun_prop)
    ((Many.measurable_series _ _).comp (measurable_chunks _))]
  exact congrArg (Measure.map · (seqLaw A)) (funext he)

end
end Astra.Orders
