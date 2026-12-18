import Many.Classification

/-! # A countable saturation and the tail zero-one law -/
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal
namespace Astra.Many
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)

private def shift (lam : ℝ) (l : List (ℕ × α × Bool)) :=
  (l.map fun k => if k.2.2 then lam^k.1*A.d k.2.1 else -(lam^k.1*A.d k.2.1)).sum

private def sat (lam : ℝ) (E : Set ℝ) :=
  ⋃ l : List (ℕ × α × Bool), (fun x => x + shift A lam l) ⁻¹' E

private lemma shift_iff (lam : ℝ) (E : Set ℝ) (n : ℕ) (b : α) (x : ℝ) :
    x + lam^n * A.d b ∈ sat A lam E ↔ x ∈ sat A lam E := by
  simp only [sat,Set.mem_iUnion,Set.mem_preimage]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨(n,b,true)::l,by simpa [shift,add_assoc] using hl⟩
  · rintro ⟨l,hl⟩
    refine ⟨(n,b,false)::l,?_⟩
    simpa [shift,add_assoc] using hl

private lemma tail_shift (lam : ℝ) (E : Set ℝ) (n : ℕ) (ω : ℕ → α) (x : ℝ) :
    x + partialSum A lam n ω ∈ sat A lam E ↔ x ∈ sat A lam E := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum
    rw [sum_range_succ,← add_assoc,shift_iff]
    exact ih

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem singular_of_not_ac {lam : ℝ} (hl : 0 < lam) (hu : lam < 1)
    (h : ¬ law A lam ≪ volume) :
    Measure.MutuallySingular (law A lam) volume := by
  classical
  have hex : ∃ E : Set ℝ, MeasurableSet E ∧ volume E = 0 ∧ law A lam E ≠ 0 := by
    by_contra! hno
    exact h (Measure.AbsolutelyContinuous.mk (fun s hs h0 => hno s hs h0))
  obtain ⟨E,hm,h0,hp⟩ := hex
  let S := sat A lam E
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun l => hm.preimage (by fun_prop))
  have hsub : E ⊆ S := fun x hx => Set.mem_iUnion.mpr ⟨[],by simpa [shift] using hx⟩
  have hnull : volume S = 0 := measure_iUnion_null fun l => by
    rw [measure_preimage_add_right,h0]
  let s (i : ℕ) := MeasurableSpace.comap (fun ω : ℕ → α => ω i) inferInstance
  have hle (i) : s i ≤ (inferInstance : MeasurableSpace (ℕ → α)) := (measurable_pi_apply i).comap_le
  have hind : iIndep s (seqLaw A) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => letterLaw A)
      (X := fun _ => fun b : α => b) (fun _ => measurable_id)
  have htail : MeasurableSet[limsup s atTop] (series A lam ⁻¹' S) := by
    rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
    intro n
    let T (ω : ℕ → α) := ∑' i : ℕ, lam^(i+n)*A.d (ω (i+n))
    have he : series A lam ⁻¹' S = T ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage,series,← (summable_term A hl.le hu ω).sum_add_tsum_nat_add n]
      rw [add_comm]
      exact tail_shift A lam E n ω (T ω)
    rw [he]
    apply MeasurableSet.preimage hS
    let : MeasurableSpace (ℕ → α) := ⨆ i, ⨆ (_ : i ≥ n), s i
    unfold T
    apply Measurable.tsum
    intro i
    have hm' : Measurable (fun ω : ℕ → α => ω (i+n)) :=
      Measurable.of_comap_le (le_iSup_of_le (i+n) (le_iSup_of_le (by omega : i+n ≥ n) le_rfl))
    exact measurable_const.mul ((measurable_of_countable A.d).comp hm')
  have hfull : law A lam S = 1 := by
    have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hle hind htail
    rw [← Measure.map_apply (measurable_series A lam) hS] at h01
    exact h01.resolve_left (fun hz => hp (measure_mono_null hsub hz))
  refine ⟨Sᶜ,hS.compl,?_,by simpa using hnull⟩
  rw [measure_compl hS (measure_ne_top _ _),hfull,measure_univ,tsub_self]

end
end Astra.Many
#print axioms Astra.Many.singular_of_not_ac
