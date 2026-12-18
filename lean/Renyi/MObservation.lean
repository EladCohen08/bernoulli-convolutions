import Renyi.StationaryStatement
import Renyi.MShannon

/-! # Arbitrary finite real observations and their exact information -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω}
    {d : Ω → ℝ} {l : ℝ}

omit [MeasurableSpace Ω] in
lemma digit_bound (hf : (Set.range d).Finite) : ∃ B : ℝ, 0 < B ∧ ∀ x, |d x| ≤ B := by
  obtain ⟨U,hu⟩ := (hf.image (fun a : ℝ => |a|)).bddAbove
  exact ⟨max U 1,lt_max_of_lt_right zero_lt_one,fun x =>
    (hu (Set.mem_image_of_mem _ (Set.mem_range_self x))).trans (le_max_left _ _)⟩

omit [MeasurableSpace Ω] in
lemma series_summable (hf : (Set.range d).Finite) (hu : |l| < 1) (T : Ω → Ω) (x : Ω) :
    Summable (fun i : ℕ => l^i*d (T^[i] x)) := by
  obtain ⟨B,_,hb⟩ := digit_bound hf
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) hu).mul_right B) ?_
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

lemma measurable_project (ht : Measurable T) (hd : Measurable d) (l : ℝ) :
    Measurable (project T d l) :=
  Measurable.tsum fun i => measurable_const.mul (hd.comp (ht.iterate i))

def observeCode [Nonempty Ω] (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) : Code T :=
  letI : Fintype (Set.range d) := hf.fintype
  letI : Nonempty (Set.range d) := Set.range_nonempty d |>.to_subtype
  let V (n : ℕ) (w : Fin n → Set.range d) := ∑ i, l^i.val * (w i).val
  { read := observation T d l
    pool := fun n => univ.image (V n)
    mem := fun n x => by
      refine mem_image.mpr ⟨fun i => ⟨d (T^[i.val] x),Set.mem_range_self _⟩,mem_univ _,?_⟩
      rw [observation,← Fin.sum_univ_eq_sum_range]
    meas := fun n => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hd.comp (ht.iterate i))
    merge := fun m a b => a+l^m*b
    append := fun m n x => by
      unfold observation
      rw [sum_range_add,mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add,mul_assoc,Nat.add_comm m i,Function.iterate_add_apply]
    cancel := fun m _ _ _ h => mul_left_cancel₀ (pow_ne_zero m hl) (add_left_cancel h)
    size := log (Fintype.card (Set.range d))
    size_nn := log_nonneg (by exact_mod_cast Fintype.card_pos)
    count := fun n => by
      have hp : 0 < (Fintype.card (Set.range d):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,← log_pow,
        exp_log (pow_pos hp _)] }

variable [IsProbabilityMeasure P]

theorem information_limit (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) :
    ∀ᵐ x ∂P, Tendsto (fun n => information P T d l n x) atTop (𝓝 (pointRate P T d l x)) := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  exact (observeCode hT.measurable hd hf hl).information_limit hT

end
end Astra.Stationary
