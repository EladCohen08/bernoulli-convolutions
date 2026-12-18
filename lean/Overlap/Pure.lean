import Overlap.Binary

/-! # Pure type via the tail zero-one law
Saturate a null set by a countable family of translations. Membership
in the saturation is unchanged by any finite prefix. -/
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal
namespace Astra.Overlap
open Density
noncomputable section

private def shift (lam : ℝ) (l : List (ℕ × Bool)) :=
  (l.map fun k => if k.2 then lam^k.1 else -(lam^k.1)).sum

private def sat (lam : ℝ) (E : Set ℝ) :=
  ⋃ l : List (ℕ × Bool), (fun x => x + shift lam l) ⁻¹' E

private lemma shift_iff (lam : ℝ) (E : Set ℝ) (n : ℕ) (b : Bool) (x : ℝ) :
    x + lam^n * dig b ∈ sat lam E ↔ x ∈ sat lam E := by
  cases b with
  | false => simp [dig]
  | true =>
    simp only [dig,ite_true,mul_one,sat,Set.mem_iUnion,Set.mem_preimage]
    constructor
    · rintro ⟨l,hl⟩
      exact ⟨(n,true)::l,by simpa [shift,add_assoc] using hl⟩
    · rintro ⟨l,hl⟩
      refine ⟨(n,false)::l,?_⟩
      simpa [shift,add_assoc] using hl

private lemma tail_shift (lam : ℝ) (E : Set ℝ) (n : ℕ) (ω : ℕ → Bool) (x : ℝ) :
    x + partSum lam n ω ∈ sat lam E ↔ x ∈ sat lam E := by
  induction n with
  | zero => simp [partSum]
  | succ n ih =>
    unfold partSum
    rw [sum_range_succ,← add_assoc,shift_iff]
    exact ih

theorem singular_of_not_ac {lam p : ℝ} (hl : 0 < lam) (hu : lam < 1)
    (h : ¬ bernoulliConv lam p ≪ volume) :
    Measure.MutuallySingular (bernoulliConv lam p) volume := by
  classical
  have hex : ∃ E : Set ℝ, MeasurableSet E ∧ volume E = 0 ∧ bernoulliConv lam p E ≠ 0 := by
    by_contra! hno
    exact h (Measure.AbsolutelyContinuous.mk (fun s hs h0 => hno s hs h0))
  obtain ⟨E,hm,h0,hp⟩ := hex
  let S := sat lam E
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun l => hm.preimage (by fun_prop))
  have hsub : E ⊆ S := fun x hx => Set.mem_iUnion.mpr ⟨[],by simpa [shift] using hx⟩
  have hnull : volume S = 0 := measure_iUnion_null fun l => by
    rw [measure_preimage_add_right,h0]
  let s (i : ℕ) := MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance
  have hle (i) : s i ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := (measurable_pi_apply i).comap_le
  have hind : iIndep s (bitsMeasure p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => bitMeasure p)
      (X := fun _ => fun b : Bool => b) (fun _ => measurable_id)
  have htail : MeasurableSet[limsup s atTop] (bcSum lam ⁻¹' S) := by
    rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
    intro n
    let T (ω : ℕ → Bool) := ∑' i : ℕ, lam^(i+n)*dig (ω (i+n))
    have he : bcSum lam ⁻¹' S = T ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage,bcSum,← (summable_term hl.le hu ω).sum_add_tsum_nat_add n]
      rw [add_comm]
      exact tail_shift lam E n ω (T ω)
    rw [he]
    apply MeasurableSet.preimage hS
    let : MeasurableSpace (ℕ → Bool) := ⨆ i, ⨆ (_ : i ≥ n), s i
    unfold T
    apply Measurable.tsum
    intro i
    have hm' : Measurable (fun ω : ℕ → Bool => ω (i+n)) :=
      Measurable.of_comap_le (le_iSup_of_le (i+n) (le_iSup_of_le (by omega : i+n ≥ n) le_rfl))
    exact measurable_const.mul ((measurable_of_countable dig).comp hm')
  have hfull : bernoulliConv lam p S = 1 := by
    have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hle hind htail
    rw [← Measure.map_apply (measurable_bcSum hl.le hu) hS] at h01
    exact h01.resolve_left (fun hz => hp (measure_mono_null hsub hz))
  refine ⟨Sᶜ,hS.compl,?_,by simpa using hnull⟩
  rw [measure_compl hS (measure_ne_top _ _),hfull,measure_univ,tsub_self]

theorem singular_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hs : ¬ IsSalem a) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    Measure.MutuallySingular (bernoulliConv a⁻¹ p) volume ↔ rate hp hq a⁻¹ ≤ log a := by
  rw [← not_lt,← non_salem_iff ha ha' halg hs hp hq]
  refine ⟨?_,singular_of_not_ac (by positivity) (inv_lt_one_of_one_lt₀ ha)⟩
  rintro ⟨S,hm,h0,hc⟩ hac
  have h1 := hac hc
  rw [measure_compl hm (measure_ne_top _ _),h0,measure_univ,tsub_zero] at h1
  exact one_ne_zero h1

end
end Astra.Overlap
#print axioms Astra.Overlap.singular_of_not_ac
#print axioms Astra.Overlap.singular_iff
