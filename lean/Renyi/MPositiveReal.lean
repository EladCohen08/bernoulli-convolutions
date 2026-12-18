import Renyi.MScaleMap

/-! # Arbitrary finite observations at a positive contraction -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} {l : ℝ}

/-- The two extra symbols provide the endpoints of a bounding interval.
Their auxiliary weights have no bearing on the source probability. -/
lemma normalize (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : 0 < l) (hu : l < 1) {G : Prop}
    (H : ∀ (S : Set ℝ) [Fintype S] (U : Path T l S) (b c : ℝ), 0 < b →
      (∀ x, d x = c + b*U.A.d (U.f x)) → G) : G := by
  obtain ⟨B,hB,hb⟩ := digit_bound hf
  let S := insert (-B) (insert B (Set.range d))
  have hS : S.Finite := (hf.insert B).insert (-B)
  let : Fintype S := hS.fintype
  let i : S := ⟨-B,Set.mem_insert _ _⟩
  let j : S := ⟨B,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  have : Nonempty S := ⟨i⟩
  have hn : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk : 0 < 2*B := by positivity
  have he (k : S) : |k.val| ≤ B := by
    rcases k with ⟨y,h⟩
    rcases h with rfl|rfl|⟨x,rfl⟩
    · simp [abs_of_pos hB]
    · simp [abs_of_pos hB]
    exact hb x
  let A : Many.Alphabet S := {
    p := fun _ => (Fintype.card S:ℝ)⁻¹
    pos := fun _ => inv_pos.mpr hn
    total := by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
    d := fun k => (k.val+B)/(2*B)
    lo := fun k => div_nonneg (by linarith [(abs_le.mp (he k)).1]) hk.le
    hi := fun k => (div_le_one hk).mpr (by linarith [(abs_le.mp (he k)).2])
    left := i
    right := j
    zero := by simp [i]
    one := by change (B+B)/(2*B) = 1; rw [← two_mul,div_self hk.ne'] }
  let f (x : Ω) : S := ⟨d x,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))⟩
  have hm : Measurable f := hd.subtype_mk
  let U : Path T l S := ⟨A,f,hm,ht,hl,hu⟩
  refine H S U (2*B) (-B) hk ?_
  intro x
  change d x = -B + 2*B*((d x+B)/(2*B))
  rw [mul_div_cancel₀ _ hk.ne']
  ring

theorem positive_local (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : 0 < l) (hu : l < 1) :
    ∀ᵐ x ∂P, LocalDimension (distribution P T d l) (project T d l x)
      (min 1 (pointRate P T d l x / (-log l))) := by
  refine normalize hT.measurable hd hf hl hu ?_
  intro S _ U b c hb ha
  exact U.affine_local hT hd ha hb

end
end Astra.Stationary
