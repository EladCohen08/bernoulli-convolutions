import Renyi.FiExtend

/-! # Overlapping cylinders that cannot merge force a strict counting surplus -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

/-- When the topological entropy does not exceed the expansion rate, a family
with disjoint descendant sets has no geometric overlap of positive length. -/
theorem no_excess (hl : l ≠ 0) (hu : |l| < 1) (hh : Low.rates A l 0 ≤ -log |l|)
    (hS : front A l S) :
    loadSum l S * volume.real (law A l).support ≤ volume.real (occupied A l S) := by
  by_contra! h
  let V := volume.real (law A l).support
  let δ := loadSum l S * V - volume.real (occupied A l S)
  let C := 8 * (1/(1-|l|))
  have hd : 0 < δ := sub_pos.mpr h
  have hc : 0 < C := by have : 0 < 1-|l| := sub_pos.mpr hu; unfold C; positivity
  have H (n : ℕ) : ∃ R, front A l R ∧
      volume.real (occupied A l R) + δ ≤ loadSum l R * V ∧ (n:ℝ) * (δ/2) ≤ C * loadSum l R := by
    induction n with
    | zero =>
      refine ⟨S,hS,by unfold δ; linarith,?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact mul_nonneg hc.le (sum_nonneg fun _ _ => by positivity)
    | succ n ih =>
      obtain ⟨R,hR,hv,hn⟩ := ih
      have he : volume.real (occupied A l R) + δ ≤ V :=
        hv.trans (mul_le_of_le_one_left measureReal_nonneg (packing_le hl hu hR hh))
      obtain ⟨T,hT,ht,ht'⟩ := fill hl hu hR hd he
      obtain ⟨hf,hf',hf''⟩ := extend_front hl hu hR hT ht
      change volume.real (occupied A l (R ∪ T)) ≤ volume.real (occupied A l R) + loadSum l T * V at hf''
      refine ⟨R ∪ T,hf,?_,?_⟩
      · rw [hf',add_mul]
        linarith only [hv,hf'']
      rw [hf',mul_add,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add hn ht'
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(δ/2))
  obtain ⟨R,hR,_,hn'⟩ := H n
  exact (div_lt_iff₀ (by positivity)).mp hn |>.not_ge
    (hn'.trans (mul_le_of_le_one_right hc.le (packing_le hl hu hR hh)))

theorem surplus (hl : l ≠ 0) (hu : |l| < 1) (hw : node A l w) (hz : node A l z)
    (hne : w ≠ z) (h : apart A l w z) (hi : 0 < volume.real (piece A l w ∩ piece A l z)) :
    -log |l| < Low.rates A l 0 := by
  have ht : front A l {w,z} := by
    constructor
    · simpa using And.intro hw hz
    rw [coe_insert,coe_singleton,Set.pairwise_pair]
    exact fun _ => ⟨h,fun n h1 h2 => (h n h2 h1).symm⟩
  by_contra! hh
  have hh' := no_excess hl hu hh ht
  have he : occupied A l {w,z} = piece A l w ∪ piece A l z := by
    ext x
    simp [occupied]
  rw [he,loadSum,sum_insert (by simpa using hne),sum_singleton,add_mul,
    ← piece_length A hl w,← piece_length A hl z] at hh'
  have hu' := measureReal_union_add_inter (μ := volume)
    (piece_compact A hl hu z).measurableSet (piece_compact A hl hu w).measure_lt_top.ne
    (piece_compact A hl hu z).measure_lt_top.ne
  linarith

end
end Astra.Fibres
