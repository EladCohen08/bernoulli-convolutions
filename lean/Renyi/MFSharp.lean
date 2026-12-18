import Renyi.MFUniqueOrder

/-! # Dimension-zero levels and supporting lines reached only in the limit -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b q d : ℝ}

lemma heavy_empty (hm : Low.Thick μ) (hq : 0 ≤ q) (hd : HasLqDimension μ q d)
    (he : a*q+(1-q)*d < 0) : heavy μ a = ∅ := by
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (record_asymptotics hm hd hc)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,hn,h⟩ := record_often μ x a hx (N+1)
  obtain ⟨S,hs,hcvr⟩ := pack_record hm hq a n
  obtain ⟨y,hy,_⟩ := hcvr x h
  have hu : 1 ≤ (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨y,hy⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc' hn0)).not_ge
    (hu.trans (hs.trans (hN n (by omega))))

theorem empty_of_negative (hm : Low.Thick μ) (hq : 0 < q) (hd : HasLqDimension μ q d)
    (he : a*q+(1-q)*d < 0) : level μ a = ∅ := by
  have ht : ∀ᶠ y in 𝓝 a, y*q+(1-q)*d < 0 :=
    ((show Continuous (fun y => y*q+(1-q)*d) by fun_prop).tendsto a).eventually
      (eventually_lt_nhds he)
  obtain ⟨y,hy,hy'⟩ := ht.exists_gt
  have hu : level μ a ⊆ heavy μ y := fun _ hx => heavy_of_level hx hy
  rw [heavy_empty hm hq.le hd hy'] at hu
  exact Set.eq_empty_of_subset_empty hu

/-- For each strictly smaller exponent there is a strict upper bound. -/
def Sharp (P : ℝ → ℝ) (a b : ℝ) :=
  ∀ c : ℝ, c < a → ∃ t : ℝ, 0 < t ∧ c*t + P t < b

/-- An extremal supporting line. Its point of contact may tend to zero or infinity. -/
structure Boundary (P : ℝ → ℝ) (a b : ℝ) : Prop where
  bound : ∀ t : ℝ, 0 < t → b ≤ a*t+P t
  near : ∀ c : ℝ, b < c → ∃ t : ℝ, 0 < t ∧ a*t+P t < c
  sharp : Sharp P a b

lemma Supports.boundary {P : ℝ → ℝ} (hs : Supports P q a b) (hq : 0 < q) :
    Boundary P a b := by
  refine ⟨hs.2,fun _ hc => ⟨q,hq,hs.1.trans_lt hc⟩,?_⟩
  intro c hc
  exact ⟨q,hq,lt_of_lt_of_eq (add_lt_add_left (mul_lt_mul_of_pos_right hc hq) _) hs.1⟩

variable {P : ℝ → ℝ} {D : ℝ → ℝ}

lemma Witness.realize (hw : Witness μ a b) (hm : Low.Thick μ)
    (hd : ∀ t, 0 < t → HasLqDimension μ t (D t))
    (hs : Sharp (fun t => (1-t)*D t) a b) :
    (level μ a).Nonempty ∧ ENNReal.ofReal b ≤ dimH (level μ a) := by
  obtain ⟨ρ,hi,hf,hu⟩ := hw
  have hv : ∀ᵐ x ∂ρ, ∀ n : ℕ, x ∉ heavy μ (a-1/((n:ℝ)+1)) := by
    rw [ae_all_iff]
    intro n
    obtain ⟨t,ht,he⟩ := hs (a-1/((n:ℝ)+1)) (sub_lt_self _ (by positivity))
    rcases le_or_gt b 0 with hb|hb
    · rw [heavy_empty hm ht.le (hd t ht) (he.trans_le hb)]
      exact ae_of_all _ fun x => Set.notMem_empty x
    have hz := hf.null ((dim_heavy hm ht.le (hd t ht) _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hb).mpr he))
    exact ae_iff.mpr (by simpa using hz)
  have hx : ∀ᵐ x ∂ρ, x ∈ level μ a := by
    filter_upwards [hu,hv] with x hx hx' using level_of_bounds hx hx'
  refine ⟨hx.exists,hf.lower ?_⟩
  have hh : ρ Set.univ ≤ ρ (level μ a) := by
    apply measure_mono_ae
    filter_upwards [hx] with x he using fun _ => he
  rw [measure_univ] at hh
  exact (zero_lt_one.trans_le hh).ne'

end
end Astra.Multifractal
