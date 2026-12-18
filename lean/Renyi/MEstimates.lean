import Renyi.MLists
import Renyi.MSigned

/-! # A two-sided estimate for dependent sources at every block length -/
open Real MeasureTheory Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} {l D : ℝ} {m : ℕ}

omit [IsProbabilityMeasure P] in
lemma pair_cut (h : CutBound P T d l (2*m) D) :
    CutBound P (T^[2]) (pair T d l) (l^2) m D := by
  intro n z w
  simp only [pair_observation,← Function.iterate_mul]
  exact h (2*n) z w

omit [IsProbabilityMeasure P] in
lemma pair_entropy (P : Measure Ω) (T : Ω → Ω) (d : Ω → ℝ) (l : ℝ) (n : ℕ) :
    entropy P (T^[2]) (pair T d l) (l^2) n = entropy P T d l (2*n) := by
  simp only [entropy,pair_observation]

lemma pair_rate (hT : MeasurePreserving T P P) (hd : Measurable d) (hf : (Set.range d).Finite)
    (hl : l ≠ 0) :
    entropyRate P (T^[2]) (pair T d l) (l^2) = 2 * entropyRate P T d l := by
  have hm : Measurable (pair T d l) := hd.add (measurable_const.mul (hd.comp hT.measurable))
  have hh := (mean (hT.iterate 2) hm (pair_finite hf T l) (pow_ne_zero 2 hl)).1
  refine tendsto_nhds_unique hh
    ((((mean hT hd hf hl).1.comp double_top).const_mul 2).congr fun n => ?_)
  simp only [Function.comp_apply,pair_entropy,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem even_limits (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), 0 ≤ E ∧ ∀ (m : ℕ) (D : ℝ), 0 < m → 1 ≤ D →
      CutBound P T d l (2*m) D →
      entropy P T d l (2*m) - (E + s*log m) - log D ≤ 2*m*entropyRate P T d l ∧
      2*m*entropyRate P T d l ≤ entropy P T d l (2*m) := by
  have hm : Measurable (pair T d l) := hd.add (measurable_const.mul (hd.comp hT.measurable))
  have h2 : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  obtain ⟨E,s,hE,he⟩ := positive_bounds (hT.iterate 2) hm
    (pair_finite hf T l) (sq_pos_of_ne_zero hl) h2
  refine ⟨E,s,hE,fun m D hm' hD h => ?_⟩
  have hh := he m D hm' hD (pair_cut h)
  rwa [pair_entropy,pair_rate hT hd hf hl,← mul_assoc,mul_comm (m:ℝ)] at hh

theorem entropy_subadd (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (m n : ℕ) :
    entropy P T d l (m+n) ≤ entropy P T d l m + entropy P T d l n := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  exact (observeCode hT.measurable hd hf hl).subadd hT m n

theorem rate_nn (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) : 0 ≤ entropyRate P T d l := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  exact integral_nonneg_of_ae (((observeCode hT.measurable hd hf hl).rate_range P).mono
    fun _ h => h.1)

/-- With a bounded loss of independence, every finite block length gives a
two-sided interval for the entropy rate. -/
theorem finite_estimate (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), 0 ≤ E ∧ ∀ (D : ℝ), 1 ≤ D → (∀ m, CutBound P T d l m D) →
      ∀ m : ℕ, 0 < m →
        entropyRate P T d l ≤ entropy P T d l m / m ∧
        entropy P T d l m / m ≤ entropyRate P T d l + (E + s*log m + log D)/m := by
  obtain ⟨E,s,hE,he⟩ := even_limits hT hd hf hl hu
  have hp := rate_nn hT hd hf hl
  have h1 : entropyRate P T d l ≤ entropy P T d l 1 := by
    simpa using entropy_upper hT hd hf hl (by decide : 0 < 1)
  refine ⟨E+entropy P T d l 1,s,by linarith,fun D hD h m hm =>
    ⟨entropy_upper hT hd hf hl hm,?_⟩⟩
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← mul_le_mul_iff_left₀ hm',add_mul,div_mul_cancel₀ _ hm'.ne',div_mul_cancel₀ _ hm'.ne']
  by_cases hsmall : m = 1
  · subst m
    simp only [Nat.cast_one,log_one,mul_zero,add_zero,mul_one]
    linarith [log_nonneg hD]
  let k := m/2
  have hk : 0 < k := by unfold k; omega
  have hh := (he k D hk hD (h _)).1
  have hs := mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hk) (show (k:ℝ) ≤ m by exact_mod_cast Nat.div_le_self m 2))
    (Nat.cast_nonneg (α := ℝ) s)
  rcases show m=2*k ∨ m=2*k+1 by unfold k; omega with h2|h2
  · have hr : entropy P T d l m = entropy P T d l (2*k) := congrArg _ h2
    have hc : (m:ℝ) = 2*k := by exact_mod_cast h2
    rw [hr]
    nlinarith
  have hr : entropy P T d l m ≤ entropy P T d l (2*k) + entropy P T d l 1 :=
    (congrArg (entropy P T d l) h2).trans_le (entropy_subadd hT hd hf hl _ _)
  have hc : (m:ℝ) = 2*k+1 := by exact_mod_cast h2
  nlinarith

end
end Astra.Stationary
#print axioms Astra.Stationary.finite_estimate
